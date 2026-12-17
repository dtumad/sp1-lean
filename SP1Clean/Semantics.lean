/-
Authors: Devon Tuma
-/
module

public import SP1Clean.Semantics.Execution.ExecutionPath
public import SP1Clean.FormalModel.ElfBootClaim
public import SP1Clean.FormalModel.ShardRelease

/-! # Native execution, ELF boot and shard admission

Use the execution path for a bounded segment with explicit endpoints. The ELF claim
fixes boot inputs. Release adds the resource and host conditions for native shards.
This import stays below the instruction circuits and their machine proofs.
-/
