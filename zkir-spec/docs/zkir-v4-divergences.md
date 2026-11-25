# ZKIR v4 implementation divergences

Three discrepancies are visible in the Rust implementation of IR 4.0 at `c7d8fd6dee401a7faba7114073e3e71edcf390f6`.  One prevents synthesis of comparisons accepted by preprocessing, one concerns the contract of `Output`, and one affects error handling in `check`.  The evidence below is source inspection at this pin.  Dedicated runtime regression results for these findings are outstanding.  Whether the verifier accepts a statement excluded by its source remains open.  [Pinned ZKIR source](https://github.com/midnightntwrk/midnight-zkir/tree/c7d8fd6dee401a7faba7114073e3e71edcf390f6)

## 1. Preprocessing accepts two comparison widths that synthesis cannot use

`LessThan` compares two unsigned integers of the requested width.  Its Rust contract assigns undefined behavior to operands exceeding that width.  Even when both operands fit, preprocessing and synthesis disagree about the supported instruction widths.  Preprocessing requires `bits < 255` and checks the operands against that exact bound.  Synthesis calls the comparison gadget with `max(bits + bits % 2, 4)`.  The pinned gadget asserts in production that this effective width is at most `F::NUM_BITS − 2`, or 253 for the native field.  [Instruction contract](../../zkir/src/ir.rs#L953-L956) · [VM width check](../../zkir/src/ir_vm.rs#L340-L363) · [Synthesis call](../../zkir/src/ir_vm.rs#L1360-L1370) · [Gadget assertion](https://github.com/midnightntwrk/midnight-zk/blob/7294e3c968533920b88185b72b8934f17d0922ff/circuits/src/field/native/native_gadget.rs#L322-L346) · [Native field width](https://github.com/midnightntwrk/midnight-zk/blob/7294e3c968533920b88185b72b8934f17d0922ff/curves/src/bls12_381/fq.rs#L375)

| Requested bits | Preprocessing with in-range operands | Effective gadget width | Production width check |
| ---: | --- | ---: | --- |
| 252 | Accepts | 252 | Passes |
| 253 | Accepts | 254 | Panics |
| 254 | Accepts | 254 | Panics |
| 255 | Rejects | — | — |

This is a completeness defect.  The source and operands can pass the VM's checks while the instruction prevents construction of the circuit.  The Agda producer also admits widths below 255, and its circuit rule models the padded operand range without the gadget's maximum.  Applying the forward theorem to this Rust pin therefore needs the additional implementation bound.  [Agda producer rule](../src/zkir-v4/Producer.agda) · [Agda circuit rule](../src/zkir-v4/Circuit.agda)

With the current gadget and padding rule, 252 is the largest supported requested width.  A repair should either reject unsupported widths consistently with a normal error or implement comparison over the full advertised range.  Regression coverage should check both passes at the four boundaries above and distinguish a returned error from a panic.

## 2. Both execution passes continue after the documented terminator

The Rust declaration says that `Output` ends execution.  Preprocessing and synthesis each check its operands against the declared return signature, append the values to the return list, and continue the instruction loop.  A following instruction therefore executes.  A second signature-matching `Output` can append a second set of returns, which also enters the communications commitment when enabled.  [Instruction contract](../../zkir/src/ir.rs#L1022-L1027) · [Preprocessing](../../zkir/src/ir_vm.rs#L865-L884) · [Synthesis](../../zkir/src/ir_vm.rs#L1706-L1725) · [Commitment input](../../zkir/src/ir_vm.rs#L972-L983)

This is a discrepancy between the instruction contract and both implementations.  It makes no difference for sources that place their only `Output` last.  Agda's producer predicate requires that placement for a nonempty return signature and permits omission for an empty signature.  If terminal placement is the language rule, validate it consistently before both passes.  If accumulation across several `Output` instructions is intentional, specify the fall-through and commitment behavior.  A regression should pin the chosen behavior for a final `Output` and for an `Output` followed by another instruction.  [Producer placement rule](../src/zkir-v4/Producer.agda#L254-L266)

## 3. A short active transcript read can panic during validation

`IrSource::check` exposes preprocessing through a `Result`.  For an active `PublicInput` or `PrivateInput`, preprocessing indexes the corresponding transcript from the current cursor through the declared type's encoded width.  If too few fields remain, Rust's slice indexing panics before the fallible decoder can report an error.  A disabled read takes the default-value branch and consumes no fields.  [Check entry point](../../zkir/src/ir.rs#L94-L99) · [Both read branches](../../zkir/src/ir_vm.rs#L449-L487)

This is an input-validation bug.  A caller handling `Err` cannot handle the short transcript through that interface.  Use a checked slice and return an error giving the stream, cursor, required width and remaining width.  Regression coverage should include exact-length and short active reads in both streams, plus a disabled read with an empty stream.
