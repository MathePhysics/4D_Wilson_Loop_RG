module

public import CoreLean.LAConstituents
public import CoreLean.LACentres
public import CoreLean.LASeqZeta

@[expose] public section

/-! # The indices of the partition under a grid map

BALABAN_CORE.tex, `def:constituents` and the proof of `prop:localised-action`(ii): the constituents of the first two
kinds are the pairs `(τ, □)` of a term and an index of the partition `{ζ_□}`: `∅` or a good cube of a step `m ⩽ n`. The
grid map carries the good cubes whose corners have their fine sites within `9L^{m_M+m}` in `X̂` (`DeepCube`) to good
cubes (`imgIdx`, `isGood_map`), and fixes `∅` (`gidxMap`, the other cubes being sent to `∅`, a value which does not
enter: their functions vanish near the sites considered). At a site `x` whose fine sites within `11L^{m_M+n}` lie in `X̂`:
* if `ζ_□(x) ≠ 0` for a cube `□` of the step `m`, then `□` is a `DeepCube` (`deepCube_of_zeta`: its corner lies
  within `2L^{m_M+m}` of `x`, `corner_fine_near`);
* for `∅` and for the `DeepCube`s, `ζ_{gidxMap(i)}(τx) = ζ_i(x)` (`gidxMap_zeta`: `seqZeta_none_map`,
  `seqZeta_some_map` with the image corner `kPt_imgIdx`).
* `DeepCube`, `gidxMap`, `deepCube_of_zeta`, `gidxMap_zeta`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

/-- **The cubes of the step `m` whose corners have their fine sites within `9L^{m_M+m}` in `X̂`.** -/
def DeepCube (G : WGrid) (m : Fin (G.n + 1)) (k : Fin 4 → Fin (stepQ G.S m)) : Prop :=
  ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 9 * ((G.S.L ^ (G.S.mM + (m : ℕ)) : ℕ) : ℤ)) → ofs (crd G.T 0 (kPt G.S m k)) w ∈ G.X

variable {G : WGrid}

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
  (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
  (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
  (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
  (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
    3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)

/-- The powers `L^{m_M+m}`, `m ⩽ n`, divide `L^{m_M+n}` and are at most it. -/
lemma pow_scale_le_n {m : ℕ} (hmn : m ≤ G.n) :
    G.S.L ^ (G.S.mM + m) ∣ G.S.L ^ (G.S.mM + G.n) ∧ G.S.L ^ (G.S.mM + m) ≤ G.S.L ^ (G.S.mM + G.n) :=
  ⟨pow_dvd_pow _ (by omega), Nat.pow_le_pow_right G.S.Lpos (by omega)⟩

include hmM hvd hdN hdN' hMs hMs' hsm hsm' in
/-- **A deep good cube is carried to a good cube.** -/
lemma isGood_imgIdx (m : Fin (G.n + 1)) (k : Fin 4 → Fin (stepQ G.S m)) (hk : IsGood G.S m k)
    (h : DeepCube G m k) :
    IsGood G.S' m (imgIdx hmM (m := m) (fun h μ => (Int.natCast_dvd_natCast.2 (pow_scale_le_n (Nat.lt_succ_iff.1 m.2)).1).trans
        (hvd h μ)) ((pow_scale_le_n (Nat.lt_succ_iff.1 m.2)).1.trans hdN)
      ((pow_scale_le_n (Nat.lt_succ_iff.1 m.2)).1.trans hdN') k
      (by have := h 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
          rwa [GridMaps.ofs_zero] at this)) := by
  have hmn : (m : ℕ) ≤ G.n := Nat.lt_succ_iff.1 m.2
  obtain ⟨hpd, hple⟩ := pow_scale_le_n (G := G) hmn
  have hple' : ((G.S.L ^ (G.S.mM + (m : ℕ)) : ℕ) : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by exact_mod_cast hple
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + (m : ℕ)) : ℕ) : ℤ) := Int.natCast_nonneg _
  obtain ⟨M, hM, hMe, hp⟩ := hMs m hmn
  obtain ⟨M', hM', hMe', hp'⟩ := hMs' m hmn
  have hmk : (m : ℕ) + 1 ≤ G.S.k := by have := G.hjk; omega
  have hmk' : (m : ℕ) + 1 ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  refine (isGood_map hmn hmk hmk' hmM hM hMe hp hM' hMe' hp' k _ ?_ ?_ ?_ ?_).1 hk
  · exact (kPt_imgIdx hmM _ _ _ (by omega) k _).symm
  · have hPn : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
    linarith only [hsm, hple', hP0, hPn]
  · have hPn : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := Int.natCast_nonneg _
    linarith only [hsm', hple', hP0, hPn]
  · intro t ht
    refine h _ fun ν => ?_
    rw [abs_mul, abs_of_nonneg hP0]
    have h1 : |t ν| ≤ 9 := abs_le.2 ⟨by linarith only [(ht ν).1], (ht ν).2⟩
    calc ((G.S.L ^ (G.S.mM + (m : ℕ)) : ℕ) : ℤ) * |t ν| ≤ ((G.S.L ^ (G.S.mM + (m : ℕ)) : ℕ) : ℤ) * 9 :=
          mul_le_mul_of_nonneg_left h1 hP0
      _ = 9 * ((G.S.L ^ (G.S.mM + (m : ℕ)) : ℕ) : ℤ) := mul_comm _ _

include hmM hvd hdN hdN' hMs hMs' hsm hsm' in
/-- **The image index** (see the module documentation). -/
def gidxMap : RetainedSmallField.GIdx G.S G.n → RetainedSmallField.GIdx G.S' G.n
  | none => none
  | some ⟨m, ⟨k, hk⟩⟩ =>
    if h : DeepCube G m k then
      some ⟨m, ⟨imgIdx hmM (m := m) (fun h μ => (Int.natCast_dvd_natCast.2
          (pow_scale_le_n (Nat.lt_succ_iff.1 m.2)).1).trans (hvd h μ))
        ((pow_scale_le_n (Nat.lt_succ_iff.1 m.2)).1.trans hdN) ((pow_scale_le_n (Nat.lt_succ_iff.1 m.2)).1.trans hdN') k
        (by have := h 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
            rwa [GridMaps.ofs_zero] at this),
        isGood_imgIdx hmM hvd hdN hdN' hMs hMs' hsm hsm' m k hk h⟩⟩
    else none

/-- **A cube whose function does not vanish at a deep site is deep** (see the module documentation). -/
lemma deepCube_of_zeta {x : Site (SequenceAverages.N0 G.T)}
    (hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 11 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x w ∈ G.X)
    (m : Fin (G.n + 1)) (k : Fin 4 → Fin (stepQ G.S m)) (hk : IsGood G.S m k)
    (hζ : zetaSite (S := G.S) (n := G.n) (some ⟨m, ⟨k, hk⟩⟩) x ≠ 0) : DeepCube G m k := by
  have hmn : (m : ℕ) ≤ G.n := Nat.lt_succ_iff.1 m.2
  have hple : ((G.S.L ^ (G.S.mM + (m : ℕ)) : ℕ) : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by
    exact_mod_cast (pow_scale_le_n (G := G) hmn).2
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.S.mM + (m : ℕ)) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hs : scaleZeta G.S m k (G.S.ef x) ≠ 0 := fun h0 => hζ (by
    show scaleZeta G.S m k (G.S.ef x) * _ = 0
    rw [h0, zero_mul])
  obtain ⟨w, hw, hkw⟩ := corner_fine_near G.S k hs
  intro w' hw'
  have hkw' : crd G.T 0 (kPt G.S m k) = ofs x w := hkw
  rw [hkw', GridMaps.ofs_ofs]
  refine hdeep _ fun ν => ?_
  have t := abs_add_le (w ν) (w' ν)
  rw [Pi.add_apply]
  linarith only [t, hw ν, hw' ν, hple, hP0]

include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s in
/-- **The functions of `∅` and of the deep cubes are carried** (see the module documentation). -/
theorem gidxMap_zeta {x : Site (SequenceAverages.N0 G.T)}
    (hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 11 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x w ∈ G.X)
    (i : RetainedSmallField.GIdx G.S G.n)
    (hi : ∀ m k hk, i = some ⟨m, ⟨k, hk⟩⟩ → DeepCube G m k) :
    zetaSite (S := G.S') (n := G.n) (gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' i) (G.τ.map x) =
      zetaSite (S := G.S) (n := G.n) i x := by
  rcases i with _ | ⟨m, ⟨k, hk⟩⟩
  · exact seqZeta_none_map hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hdeep
  · have h := hi m k hk rfl
    have hkX : crd G.T 0 (kPt G.S m k) ∈ G.X := by
      have := h 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
      rwa [GridMaps.ofs_zero] at this
    show seqZeta G.S' G.n (gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' (some ⟨m, ⟨k, hk⟩⟩)) (G.T'.ef (G.τ.map x)) =
      seqZeta G.S G.n (some ⟨m, ⟨k, hk⟩⟩) (G.T.ef x)
    simp only [gidxMap, dif_pos h]
    exact seqZeta_some_map hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hdeep m k hk _ _
      (kPt_imgIdx hmM _ _ _ (by have := G.hjk; rw [G.hk]; omega) k hkX) hkX

end WGrid
end GridMaps
end CoreLean
