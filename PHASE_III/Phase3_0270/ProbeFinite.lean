import Phase3_0270.BornProbe

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFOutletLimit CNNA.PaperEActual CNNA.JointStep CNNA.JointReduction
open CNNA.BornTerminal (Graph)
open CNNA.BornLimit
namespace CNNA.PaperEProbe

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "H" => c109Half

theorem move_signal (p : N) (n : TreeN → TreeN) (hn : Adequate p n)
    (d : Bool) (y r : TreeN → V p)
    (hy : ∀ j, Graph p SixArm.six j (rotor j) d (source p) (y j))
    {a b : F} (hr : ConvergesTo (fun j => E p (r j)) a)
    (h : ConvergesTo (fun j => polar p (r j) (tail p y j)) b) :
    ConvergesTo (fun j => polar p (r j) (finiteTail p n d j)) b := by
  have hh : ConvergesTo (fun j => B p (tail p y j) (r j)) b := by
    apply change_limit h
    intro j
    rw [polar_eq,omegaHaarCompletion_pair_comm]
  apply change_limit (move_reference p _ _ _ (small_error p n hn d y hy) hr hh)
  intro j
  rw [polar_eq,omegaHaarCompletion_pair_comm]

theorem finite_signals (p : N) (m n : TreeN → TreeN) (hm : Adequate p m) (hn : Adequate p n) :
    ConvergesTo (fun j => polar p (cal p m j) (finiteTail p n false j)) (H*H) ∧
    ConvergesTo (fun j => polar p (cal p m j) (finiteTail p n true j)) (-(H*H)) := by
  obtain ⟨y,z,hy,hz,_,hr⟩ := (quarter p).2.2.2
  have hc := energy_move p (cal p m) (tail p y) hr.1 (small_error p m hm false y hy)
  have hh := calibrated p m hm y z hy hr
  exact ⟨move_signal p n hn false y (cal p m) hy hc hh.1,
         move_signal p n hn true z (cal p m) hz hc hh.2⟩

theorem finite_launch (p : N) :
    ∃ n : TreeN → TreeN, LongWindow n ∧ Adequate p n ∧
      ConvergesTo (fun j => polar p (cal p n j) (finiteTail p n false j)) (H*H) ∧
      ConvergesTo (fun j => polar p (cal p n j) (finiteTail p n true j)) (-(H*H)) := by
  obtain ⟨n,hw,hn⟩ := schedule p
  exact ⟨n,hw,hn,finite_signals p n n hn hn⟩

end CNNA.PaperEProbe
