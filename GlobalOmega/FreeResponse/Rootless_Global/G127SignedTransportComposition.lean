import Rootless_Global.G121SignedOperatorNaturality

namespace LocalStar
namespace Rootless

namespace SignedResponseMorphism

def identity {V D : Type} (R : SignedResponseIso V D) :
    SignedResponseMorphism R R where
  pot := fun v => v
  cur := fun d => d
  pot_neg := fun _ => rfl
  cur_neg := fun _ => rfl
  pot_to := fun _ => rfl
  cur_from := fun _ => rfl

def compose {V D V' D' V'' D'' : Type}
    {R : SignedResponseIso V D}
    {S : SignedResponseIso V' D'}
    {T : SignedResponseIso V'' D''}
    (M : SignedResponseMorphism R S)
    (N : SignedResponseMorphism S T) :
    SignedResponseMorphism R T where
  pot := fun v => N.pot (M.pot v)
  cur := fun d => N.cur (M.cur d)
  pot_neg := by
    intro v
    rw [M.pot_neg, N.pot_neg]
  cur_neg := by
    intro d
    rw [M.cur_neg, N.cur_neg]
  pot_to := by
    intro v
    rw [M.pot_to, N.pot_to]
  cur_from := by
    intro d
    rw [M.cur_from, N.cur_from]

theorem pairMap_compose
    {V D V' D' V'' D'' : Type}
    {R : SignedResponseIso V D}
    {S : SignedResponseIso V' D'}
    {T : SignedResponseIso V'' D''}
    (M : SignedResponseMorphism R S)
    (N : SignedResponseMorphism S T)
    (p : V × D) :
    (compose M N).pairMap p = N.pairMap (M.pairMap p) := by
  cases p with
  | mk v d => rfl

theorem complex_composite_natural
    {V D V' D' V'' D'' : Type}
    {R : SignedResponseIso V D}
    {S : SignedResponseIso V' D'}
    {T : SignedResponseIso V'' D''}
    (M : SignedResponseMorphism R S)
    (N : SignedResponseMorphism S T)
    (p : V × D) :
    (compose M N).pairMap (R.complex p) =
      T.complex ((compose M N).pairMap p) :=
  (compose M N).complex_natural p

theorem split_composite_natural
    {V D V' D' V'' D'' : Type}
    {R : SignedResponseIso V D}
    {S : SignedResponseIso V' D'}
    {T : SignedResponseIso V'' D''}
    (M : SignedResponseMorphism R S)
    (N : SignedResponseMorphism S T)
    (p : V × D) :
    (compose M N).pairMap (R.split p) =
      T.split ((compose M N).pairMap p) :=
  (compose M N).split_natural p

end SignedResponseMorphism
end Rootless
end LocalStar
