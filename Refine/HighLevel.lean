import Refine.HighLevel.Bounds
import Refine.HighLevel.Flow
import Refine.HighLevel.Proofs

attribute [refine_cost] Refine.HighLevel.budget Refine.HighLevel.Flow.staticBudget
  Refine.HighLevel.Index.upper Refine.HighLevel.Index.work Refine.HighLevel.SignedIndex.work
  Refine.HighLevel.Word.work Refine.HighLevel.Test.work
  Refine.HighLevel.Scalar.work Refine.HighLevel.Pointer.work Refine.HighLevel.ScalarOp.primitive
  Refine.HighLevel.ScalarOp.indexPrimitive Refine.HighLevel.WordOp.primitive
  Refine.HighLevel.DoubleOp.primitive Refine.HighLevel.eventWork Refine.HighLevel.unitCost
