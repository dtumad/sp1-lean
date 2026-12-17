/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Soundness.Shard.Contract
public import SP1Clean.Soundness.SP1Ensemble
public import SP1Clean.Proofs.Completeness.Assembly
public import SP1Clean.Proofs.Completeness.InstalledInstructionTables

/-! # Shard contracts and the instruction table builders

The shard contract states admissibility at complete execution boundaries.
The core witness builds unpadded instruction tables. The installed builder
adds permission requests, ordinary receipts and demand padding.
-/
