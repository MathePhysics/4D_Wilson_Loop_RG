module

public import CoreLean.LACubeB
public import CoreLean.LAGeom1
public import CoreLean.LAGeom2

@[expose] public section

/-! # The inner domains of corresponding cubes under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the fine sites of the inner domain of `□'₀` are
the images of those of `□₀`, which lie in `X̂`. Both are the fine sites of `□₀`, resp. `□'₀`, in the cell of the side
`2(6s − r)` about the centre `p = z + s/2`, resp. `p' = τ(z) + s/2` (`inner_cube0_iff`, the size `(21 + 5R₁)M₁ ≤ 6s`
from `6R₁M₁ ≤ M_c` and `L²M_c ≤ M`, `inner_size`), and the fine sites of `□'₀` are the images of those of `□₀`
(`cube0_map`), with the same offsets from `z`, resp. `τ(z)` (`mem_cell_offset_map`).
* `inner_size`, `kX_of_deep`, `cubeΩ_map`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

/-- **`(21 + 5R₁)M₁ ≤ 6L^{m_M+n}`**, from `6R₁M₁ ≤ M_c` (`eq:layer-condition-operators`), `M₁ ≤ M_c` and
`L²M_c ≤ M` (`eq:block-size`). -/
lemma inner_size {N : ℕ} [NeZero N] {Gg : GaugeGroup N} {hG : Gg.LieInput} {S : SeqDom} (Q : PairSetting hG S)
    (n : ℕ) : (21 + 5 * Q.P.R₁) * S.L ^ Q.P.m₁ ≤ 6 * S.L ^ (S.mM + n) := by
  have hcond := Q.isMc.1.2.2.2.2.2.2.1
  rw [Q.layer_R₁, Q.layer_M₁] at hcond
  have h6 : 6 * (Q.P.R₁ * S.L ^ Q.P.m₁) ≤ S.L ^ Q.mc := by
    have h : ((6 * (Q.P.R₁ * S.L ^ Q.P.m₁) : ℕ) : ℝ) ≤ ((S.L ^ Q.mc : ℕ) : ℝ) := by
      push_cast; linarith only [hcond]
    exact_mod_cast h
  have hL3 : 3 ≤ S.L := S.three_le_L
  have hmc2 := WGrid.mc_add_two_le Q
  have h1 : S.L ^ Q.P.m₁ ≤ S.L ^ Q.mc := Nat.pow_le_pow_right (by omega) Q.m₁_le
  have h2 : S.L ^ Q.mc * 9 ≤ S.L ^ (S.mM + n) := by
    have e : S.L ^ (Q.mc + 2) = S.L ^ Q.mc * (S.L * S.L) := by rw [pow_add, sq]
    have h3 : S.L ^ Q.mc * 9 ≤ S.L ^ Q.mc * (S.L * S.L) := Nat.mul_le_mul_left _ (by
      have := Nat.mul_le_mul hL3 hL3; omega)
    have h4 : S.L ^ (Q.mc + 2) ≤ S.L ^ (S.mM + n) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [e] at h4
    omega
  have e : (21 + 5 * Q.P.R₁) * S.L ^ Q.P.m₁ = 21 * S.L ^ Q.P.m₁ + 5 * (Q.P.R₁ * S.L ^ Q.P.m₁) := by ring
  rw [e]
  generalize Q.P.R₁ * S.L ^ Q.P.m₁ = RX at h6 ⊢
  omega

namespace WGrid

variable {G : WGrid} (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)

/-- **The fine site of `sk` lies in `X̂`** for a cube whose box of the radius `12P` about it does (`deep_of_F3`). -/
lemma kX_of_deep (k : Fin 4 → Fin (stepQ G.S G.n))
    (hd : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X) :
    crd G.T 0 (kPt G.S G.n k) ∈ G.X := by
  have h := hd 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
  rwa [GridMaps.ofs_zero] at h

include hmM hvd hdN hdN' h10 h10' in
/-- **The fine sites of the inner domain of `□'₀` are the images of those of `□₀`, which lie in `X̂`** (see the
module documentation). -/
theorem cubeΩ_map {N : ℕ} [NeZero N] {Gg : GaugeGroup N} {hG : Gg.LieInput} (Q : PairSetting hG G.S)
    (hmcS : Q.mc ≤ G.S'.mT) (hn : G.n + 1 ≤ G.S.k) (hn' : G.n + 1 ≤ G.S'.k) (k : Fin 4 → Fin (stepQ G.S G.n))
    (hd : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
      ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X)
    (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X) :
    G.T.ef ⁻¹' cubeΩ G.S Q G.n hn k ⊆ G.X ∧
      G.τ.map '' (G.T.ef ⁻¹' cubeΩ G.S Q G.n hn k) =
        G.T'.ef ⁻¹' cubeΩ G.S' (Q.transport G.S' G.hL hmM hmcS) G.n hn' (imgIdx hmM hvd hdN hdN' k hkX) := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hP
  set k' := imgIdx hmM hvd hdN hdN' k hkX with hk'
  set z : Site (SequenceAverages.N0 G.T) := crd G.T 0 (kPt G.S G.n k) with hzdef
  set s := stepSide G.S G.n with hsdef
  set A : ℝ := 2 * (6 * s - (21 + 5 * (Q.P.R₁ : ℝ)) * ((G.S.L : ℝ) ^ Q.P.m₁ * SequenceAverages.a0 G.T)) with hAdef
  have hmk : G.n ≤ G.S.k := by omega
  have hmk' : G.n ≤ G.S'.k := by omega
  have ha := CoreLean.SequenceAverages.a0_pos G.T
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hPa : (0 : ℝ) ≤ (P : ℝ) * SequenceAverages.a0 G.T := by positivity
  have hs : s = (P : ℝ) * SequenceAverages.a0 G.T := CoreLean.RetainedSmallField.stepSide_eq G.S G.n
  have hs' : stepSide G.S' G.n = s := stepSide_corr hmM G.n
  have h60 : 60 * P < SequenceAverages.N0 G.T := sixtyP_lt h10
  have h60' : 60 * P < SequenceAverages.N0 G.T' := sixtyP_lt' hmM h10'
  have hsize := inner_size Q G.n
  have hm₁ : Q.P.m₁ ≤ G.S.mM + G.n := by have := mc_add_two_le Q; have := Q.m₁_le; omega
  -- the size `A ≥ 0`
  have hA0 : 0 ≤ A := by
    have h1 : (((21 + 5 * Q.P.R₁) * G.S.L ^ Q.P.m₁ : ℕ) : ℝ) ≤ ((6 * P : ℕ) : ℝ) := by exact_mod_cast hsize
    push_cast at h1
    have h2 := mul_le_mul_of_nonneg_right h1 ha.le
    rw [hAdef, hs]
    linarith only [h2]
  -- the inner domains as cells, in both settings
  have hchar : ∀ x : Site (SequenceAverages.N0 G.T),
      G.T.ef x ∈ cubeΩ G.S Q G.n hn k ↔ G.T.ef x ∈ cell A (cornerPt G.S G.n k) :=
    fun x => inner_cube0_iff G.S hmk k hm₁ hsize h60 x
  have hsize' : (21 + 5 * (Q.transport G.S' G.hL hmM hmcS).P.R₁) * G.S'.L ^ (Q.transport G.S' G.hL hmM hmcS).P.m₁ ≤
      6 * G.S'.L ^ (G.S'.mM + G.n) := by
    show (21 + 5 * Q.P.R₁) * G.S'.L ^ Q.P.m₁ ≤ 6 * G.S'.L ^ (G.S'.mM + G.n)
    rw [show G.S'.L = G.S.L from G.hL, hmM]; exact hsize
  have h60S' : 60 * G.S'.L ^ (G.S'.mM + G.n) < SequenceAverages.N0 G.S' := by
    rw [show G.S'.L = G.S.L from G.hL, hmM]; exact h60'
  have hA' : 2 * (6 * stepSide G.S' G.n - (21 + 5 * ((Q.transport G.S' G.hL hmM hmcS).P.R₁ : ℝ)) *
      ((G.S'.L : ℝ) ^ (Q.transport G.S' G.hL hmM hmcS).P.m₁ * SequenceAverages.a0 G.S')) = A := by
    rw [hs', hAdef]
    show 2 * (6 * s - (21 + 5 * (Q.P.R₁ : ℝ)) * ((G.S'.L : ℝ) ^ Q.P.m₁ * SequenceAverages.a0 G.T')) = _
    rw [a0_eq_real, show G.S'.L = G.S.L from G.hL]
  have hchar' : ∀ x' : Site (SequenceAverages.N0 G.T'),
      G.T'.ef x' ∈ cubeΩ G.S' (Q.transport G.S' G.hL hmM hmcS) G.n hn' k' ↔ G.T'.ef x' ∈ cell A (cornerPt G.S' G.n k') := by
    intro x'
    rw [← hA']
    exact inner_cube0_iff G.S' hmk' k' (by rw [hmM]; exact hm₁) hsize' h60S' x'
  -- the centres
  have hz : G.T.ef z = kPt G.S G.n k := by
    have hkL := kPt_lat G.S G.n k
    rw [CoreLean.RetainedSmallField.stepSide_eq] at hkL
    exact ef_crd_of_lat G.T hkL
  have hz' : G.T'.ef (G.τ.map z) = kPt G.S' G.n k' := (kPt_imgIdx hmM hvd hdN hdN' hmk' k hkX).symm
  have hp : cornerPt G.S G.n k = fun ν => G.T.ef z ν + ((s / 2 : ℝ) : AddCircle (ellT G.T.L G.T.mT)) := by
    rw [cornerPt_eq_offset, hz, ← hsdef]
    rfl
  have hp' : cornerPt G.S' G.n k' = fun ν => G.T'.ef (G.τ.map z) ν + ((s / 2 : ℝ) : AddCircle (ellT G.T'.L G.T'.mT)) := by
    rw [cornerPt_eq_offset, hz', hs']
    rfl
  -- the cells about the centres correspond at the fine sites of `□₀`
  have hℓ : ellT G.T.L G.T.mT = (SequenceAverages.N0 G.T : ℝ) * SequenceAverages.a0 G.T :=
    ellT_eq_N G.T.Lpos (N0_eq G.T)
  have hℓ' : ellT G.T'.L G.T'.mT = (SequenceAverages.N0 G.T' : ℝ) * SequenceAverages.a0 G.T := by
    rw [← a0_eq_real (G := G)]; exact ellT_eq_N G.T'.Lpos (N0_eq G.T')
  have hsmR : 16 * ((P : ℝ) * SequenceAverages.a0 G.T) ≤ ellT G.T.L G.T.mT := by
    have h : ((60 * P : ℕ) : ℝ) ≤ (SequenceAverages.N0 G.T : ℝ) := by exact_mod_cast h60.le
    push_cast at h
    have := mul_le_mul_of_nonneg_right h ha.le
    rw [hℓ]; linarith only [this, hPa]
  have hsmR' : 16 * ((P : ℝ) * SequenceAverages.a0 G.T) ≤ ellT G.T'.L G.T'.mT := by
    have h : ((60 * P : ℕ) : ℝ) ≤ (SequenceAverages.N0 G.T' : ℝ) := by exact_mod_cast h60'.le
    push_cast at h
    have := mul_le_mul_of_nonneg_right h ha.le
    rw [hℓ']; linarith only [this, hPa]
  have hbound : ∀ d : ℤ, |d| ≤ 7 * (P : ℤ) →
      2 * |(d : ℝ) * SequenceAverages.a0 G.T - (fun _ : Fin 4 => s / 2) 0| ≤ 16 * ((P : ℝ) * SequenceAverages.a0 G.T) := by
    intro d hd
    have hdR : |(d : ℝ)| ≤ 7 * (P : ℝ) := by exact_mod_cast hd
    obtain ⟨hl, hu⟩ := abs_le.1 hdR
    have hu' := mul_le_mul_of_nonneg_right hu ha.le
    have hl' := mul_le_mul_of_nonneg_right hl ha.le
    have h : |(d : ℝ) * SequenceAverages.a0 G.T - s / 2| ≤ 8 * ((P : ℝ) * SequenceAverages.a0 G.T) :=
      abs_le.2 ⟨by rw [hs]; linarith only [hl', hPa], by rw [hs]; linarith only [hu', hPa]⟩
    show 2 * |(d : ℝ) * SequenceAverages.a0 G.T - s / 2| ≤ _
    linarith only [h]
  obtain ⟨hWX, hWW⟩ := cube0_map hmM hvd hdN hdN' h10 h10' k hd hkX
  have hcell : ∀ x, G.T.ef x ∈ cube0 G.S G.n k →
      (G.T'.ef (G.τ.map x) ∈ cell A (cornerPt G.S' G.n k') ↔ G.T.ef x ∈ cell A (cornerPt G.S G.n k)) := by
    intro x hx
    have hxz := cube0_near k hx
    rw [hp, hp']
    exact mem_cell_offset_map hkX (hWX hx) (fun _ => s / 2) hA0
      (fun ν => (hbound _ (hxz ν)).trans hsmR) (fun ν => (hbound _ (hxz ν)).trans hsmR')
  have hsub : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ cubeΩ G.S Q G.n hn k → G.T.ef x ∈ cube0 G.S G.n k :=
    fun x hx => RetainedVariational.retained_support_inner_subset _ _ _ _ hx
  have hsub' : ∀ x' : Site (SequenceAverages.N0 G.T'),
      G.T'.ef x' ∈ cubeΩ G.S' (Q.transport G.S' G.hL hmM hmcS) G.n hn' k' → G.T'.ef x' ∈ cube0 G.S' G.n k' :=
    fun x' hx' => RetainedVariational.retained_support_inner_subset _ _ _ _ hx'
  refine ⟨fun x hx => hWX (hsub x hx), ?_⟩
  ext x'
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hchar' _).2 ((hcell x (hsub x hx)).2 ((hchar x).1 hx))
  · intro hx'
    have hx0 : x' ∈ G.T'.ef ⁻¹' cube0 G.S' G.n k' := hsub' x' hx'
    rw [← hWW] at hx0
    obtain ⟨x, hx, rfl⟩ := hx0
    exact ⟨x, (hchar x).2 ((hcell x hx).1 ((hchar' _).1 hx')), rfl⟩

end WGrid
end GridMaps
end CoreLean
