/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Export.ElfBoot
public import SP1Clean.Export.NativeAir
public import SP1Clean.Export.NativeShardRealization

/-! # Native verification, ELF witness construction and AIR lowering

The realization theorem concerns the Lean verifier. The backend program is a
separate lowering target. Rust comparisons are executable integration tests.
-/
