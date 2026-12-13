module

public import TreeNumbers.PathTriples

@[expose] public section

theorem adv_ne23_of_gt {α : Type} (p2 p3 : Word α) (gt : TreeN.PathLT (Word.pathSum p3) (Word.pathSum p2)) : p2 ≠ p3 := by
  intro h
  subst h
  exact TreeN.lt_irrefl _ gt

end
