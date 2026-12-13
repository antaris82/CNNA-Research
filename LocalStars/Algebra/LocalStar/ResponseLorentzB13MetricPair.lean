module

public import LocalStar.ResponseLorentzB13SpectralCarrier

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b13mPair (x y : LV four → QStar) : QStar :=
  sumV four (fun u => x u * y u)

def b13mGram (x y : LV four → QStar) : QStar :=
  sumV four (fun u => x u * act b12RawForm y u)

theorem b13m_pair_symm (x y : LV four → QStar) :
    b13mPair x y = b13mPair y x := by
  unfold b13mPair
  apply sumV_congr
  intro u
  exact mul_comm (x u) (y u)

theorem b13m_gram_eigen_pos (x y : LV four → QStar)
    (hy : ∀ u, act b12RawForm y u = y u) :
    b13mGram x y = b13mPair x y := by
  unfold b13mGram b13mPair
  apply sumV_congr
  intro u
  rw [hy u]

theorem b13m_gram_eigen_neg (x y : LV four → QStar)
    (hy : ∀ u, act b12RawForm y u = -y u) :
    b13mGram x y = -b13mPair x y := by
  unfold b13mGram b13mPair
  calc
    sumV four (fun u => x u * act b12RawForm y u) =
        sumV four (fun u => -(x u * y u)) := by
      apply sumV_congr
      intro u
      rw [hy u, mul_neg]
    _ = -sumV four (fun u => x u * y u) := sumV_neg _

theorem b13m_gram_longitudinal :
    b13mGram b13c_longitudinal b13c_longitudinal =
      b13mPair b13c_longitudinal b13c_longitudinal :=
  b13m_gram_eigen_pos _ _ b13g_J_longitudinal

theorem b13m_gram_transverse_1 :
    b13mGram b13c_transverse_1 b13c_transverse_1 =
      -b13mPair b13c_transverse_1 b13c_transverse_1 :=
  b13m_gram_eigen_neg _ _ b13g_J_transverse_1

theorem b13m_gram_transverse_2 :
    b13mGram b13c_transverse_2 b13c_transverse_2 =
      -b13mPair b13c_transverse_2 b13c_transverse_2 :=
  b13m_gram_eigen_neg _ _ b13g_J_transverse_2

theorem b13m_gram_transverse_3 :
    b13mGram b13c_transverse_3 b13c_transverse_3 =
      -b13mPair b13c_transverse_3 b13c_transverse_3 :=
  b13m_gram_eigen_neg _ _ b13g_J_transverse_3

end PLie
end LocalStar
