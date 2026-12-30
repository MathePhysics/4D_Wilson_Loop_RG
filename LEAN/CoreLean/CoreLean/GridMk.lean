module

public import CoreLean.GridBox
public import CoreLean.GridSBI2
public import CoreLean.WilsonLoop.Core.VariationalCovariance
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section

/-! # The bundled setting from two step settings

The transports were proved in a bundled setting `WGrid` which carries, besides the data of `def:grid-maps` (two step
settings with the same `L`, `k`, `n`, `M_w`, the walk sequences, a grid map `τ` of a set `X` of fine sites of the
region `𝒪` into `𝒪'`, the numbers `e`, `m'` of the cubes), three radii of the proofs, `ρ_B`, `R_d`, `R`, and size
conditions. These are not hypotheses of `lem:walk-locality`: the radii are chosen here, `R = 8L^{n+1}` (the boxes of
the transports of the levels up to `n + 1`, `radW ≤ 7L^j`), `R_d = ρ₀/a₀ + 1` (`ρ₀ = 5M_wa_n + 2L^eΣ_{i<n}a_i`, the radius
of the local data of a cube), `ρ_B = R_d + 2M_wa_n`, and the size conditions follow from the block size of the step
settings, `M ≥ (20 + 2R_W)LM_w` (`eq:block-size`), from `10M < L^{m_𝕋}`, from `e + 1 ≤ m_w`, and from `L ≥ 5`,
`R_W ≥ 30` (`WGrid.ofSetting`). The construction also supplies `ρ_B ≥ R_d + 2M_wa_n`, the hypothesis `hρd` of the
transports (`ofSetting_hρd`).
* `two_geom_le`, `mkRd`, `mkR`, `mkρB`, `WGrid.ofSetting`, `WGrid.ofSetting_hρd`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity SequenceAverages RetainedUnit

/-- `2Σ_{i<n}L^i ≤ L^n` for `L ≥ 3`. -/
lemma two_geom_le {L : ℕ} (hL : 3 ≤ L) (n : ℕ) : 2 * ∑ i ∈ Finset.range n, L ^ i ≤ L ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have h1 : 2 * ∑ i ∈ Finset.range n, L ^ i + 2 * L ^ n ≤ 3 * L ^ n := by omega
    have h2 : 3 * L ^ n ≤ L ^ n * L := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hL
    omega

/-- `R_d = ρ₀/a₀ + 1`, `ρ₀ = 5M_wa_n + 2L^eΣ_{i<n}a_i`, in the unit `a₀`. -/
def mkRd (L mw n e : ℕ) : ℕ := 5 * L ^ (mw + n) + 2 * L ^ e * ∑ i ∈ Finset.range n, L ^ i + 1

/-- `R = 8L^{n+1}`. -/
def mkR (L n : ℕ) : ℕ := 8 * L ^ (n + 1)

/-- `ρ_B = R_d + 4M_wa_n`. -/
def mkρB (L mw n e : ℕ) : ℕ := mkRd L mw n e + 4 * L ^ (mw + n)

section Sizes

variable {L mw n e : ℕ} (hL5 : 5 ≤ L) (heM : e + 1 ≤ mw)

include hL5 heM in
/-- `5L^{e+n} ≤ L^{m_w+n}`. -/
lemma five_Len_le : 5 * L ^ (e + n) ≤ L ^ (mw + n) := by
  have h1 : L ^ (e + n) * L ≤ L ^ (mw + n) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 5 * L ^ (e + n) ≤ L ^ (e + n) * L := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hL5
  omega

include hL5 in
/-- `2L^eΣ_{i<n}L^i ≤ L^{e+n}`. -/
lemma sum_part_le : 2 * L ^ e * ∑ i ∈ Finset.range n, L ^ i ≤ L ^ (e + n) := by
  have := two_geom_le (L := L) (by omega) n
  calc 2 * L ^ e * ∑ i ∈ Finset.range n, L ^ i = L ^ e * (2 * ∑ i ∈ Finset.range n, L ^ i) := by ring
    _ ≤ L ^ e * L ^ n := Nat.mul_le_mul_left _ this
    _ = L ^ (e + n) := (pow_add L e n).symm

include hL5 heM in
lemma mkρB_le : mkρB L mw n e + 1 ≤ 10 * L ^ (mw + n) := by
  unfold mkρB mkRd
  have h1 := five_Len_le hL5 heM (n := n)
  have h2 := sum_part_le (n := n) (e := e) hL5
  have hP : 1 ≤ L ^ (e + n) := Nat.one_le_pow _ _ (by omega)
  omega

include hL5 in
lemma mkR_le (h2 : 2 ≤ mw) : mkR L n ≤ 2 * L ^ (mw + n) := by
  unfold mkR
  have h1 : L ^ (n + 1) * L ≤ L ^ (mw + n) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 4 * L ^ (n + 1) ≤ L ^ (n + 1) * L := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  omega

end Sizes

section Radii

/-- **`ρ₀` of a cube of the level `n`** in the unit `a₀`: `5L^{m_M+n} + 2L^eΣ_{i<n}L^i`. -/
lemma cubeSpec_rho0 (T : SeqDom) {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} (e m' : ℕ) (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ T.mM) (q : Cube T hM hR) (hj : (q.1 : ℕ) ≤ T.k) {n : ℕ} (hq : (q.1 : ℕ) = n) :
    (cubeSpec T e m' 0 hme heM q.1 hj (cubeC hM hR (q := q))).ρ 0 =
      ((5 * T.L ^ (T.mM + n) + 2 * T.L ^ e * ∑ i ∈ Finset.range n, T.L ^ i : ℕ) : ℝ) * eta T.L T.k := by
  show (5 + ((0 : ℕ) : ℝ)) * (((T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k q.1) +
    2 * ((T.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp T.L T.k i = _
  rw [hq, ← Finset.range_eq_Ico]
  simp only [sp, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_zero, add_zero,
    ← Finset.sum_mul, pow_add]
  ring

/-- `Aa₀ + a₀ = (A + 1)a₀`. -/
lemma rd_of (L k A : ℕ) : (A : ℝ) * eta L k + eta L k ≤ ((A + 1 : ℕ) : ℝ) * eta L k := by
  push_cast; linarith

/-- **The region of a cube and one block lie in half the torus** when `2A + L^{m'+n+1} ≤ 2L^{m_𝕋+k}`, `A` the radius
in the unit `a₀`. -/
lemma small_of (L k mT n m' A : ℕ) (hL : 0 < L) (hnat : 2 * A + L ^ m' * L ^ (n + 1) ≤ 2 * L ^ (mT + k)) :
    (A : ℝ) * eta L k + ((L ^ m' : ℕ) : ℝ) * sp L k (n + 1) / 2 ≤ ellT L mT / 2 := by
  have ha0 : 0 < eta L k := by unfold eta; positivity
  have hm : ellT L mT / 2 = (L : ℝ) ^ (mT + k) * eta L k := by
    unfold ellT eta
    rw [pow_add, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    ring
  have hcast : (2 * A + L ^ m' * L ^ (n + 1) : ℝ) ≤ 2 * (L : ℝ) ^ (mT + k) := by exact_mod_cast hnat
  have key : (A : ℝ) + (L : ℝ) ^ m' * (L : ℝ) ^ (n + 1) / 2 ≤ (L : ℝ) ^ (mT + k) := by linarith
  rw [hm]
  unfold sp
  push_cast
  calc (A : ℝ) * eta L k + (L : ℝ) ^ m' * ((L : ℝ) ^ (n + 1) * eta L k) / 2
      = ((A : ℝ) + (L : ℝ) ^ m' * (L : ℝ) ^ (n + 1) / 2) * eta L k := by ring
    _ ≤ (L : ℝ) ^ (mT + k) * eta L k := mul_le_mul_of_nonneg_right key ha0.le

end Radii

section Region

open SequenceIndex BlockFormDirichlet.LayerBump Blocks

variable (S S' : SeqDom) {n : ℕ} (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hmw' : mw ≤ (oldSeq S' n).mM)
  (hC : RetainedBaseCells (oldSeq S n) mw) (hC' : RetainedBaseCells (oldSeq S' n) mw)

omit S S' hmw hmw' hC hC' in
/-- **A site of `𝒪 = Ω_{n+1}` and its forward neighbours lie in every wide domain**: `𝒪 ⊆ Ω₁`, and the neighbours are
within `a₀` of the site. -/
lemma mem_of_isWide {S : SeqDom} {n : ℕ} {ΩD : Set (Tor (ellT S.L S.mT))} (h : S.IsWide ΩD)
    {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ S.Ω (n + 1)) :
    S.ef x ∈ ΩD ∧ ∀ μ, S.ef (x + unit _ μ) ∈ ΩD := by
  rcases h with rfl | h
  · exact ⟨Set.mem_univ _, fun _ => Set.mem_univ _⟩
  have h1 : S.ef x ∈ S.Ω 1 := S.Ω_anti (Nat.succ_le_succ (Nat.zero_le n)) hx
  have h0 : SequenceAverages.a0 S = Lattices.sp S.L S.k 0 := by simp [Lattices.sp]
  have hs := Lattices.sp_pos (k := S.k) S.Lpos 1
  refine ⟨h _ ⟨_, h1, by rw [dist_self]; positivity⟩, fun μ => h _ ⟨_, h1, (dist_ef_add_unit x μ).trans ?_⟩⟩
  rw [h0]
  linarith [S.sp_mono_one]

/-- **In the region `𝒪` the domains of the two walk sequences correspond**: the points of `Ω_{n+1}` lie in every
`Ω_i`, `i ≤ n`, and the walk sequences have no domain above `n`. -/
lemma layersCorr_of_region {X : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))}
    (τ : GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw hmw' hC') n X)
    (hO : ∀ x ∈ X, S.ef x ∈ S.Ω (n + 1)) (hO' : ∀ x ∈ X, S'.ef (τ.map x) ∈ S'.Ω (n + 1)) : τ.LayersCorr :=
  fun x hx i => by
    show (S'.ef (τ.map x) ∈ if i ≤ n then S'.Ω i else ∅) ↔ (S.ef x ∈ if i ≤ n then S.Ω i else ∅)
    by_cases h : i ≤ n
    · rw [if_pos h, if_pos h]
      exact iff_of_true (S'.Ω_anti (by omega) (hO' x hx)) (S.Ω_anti (by omega) (hO x hx))
    · rw [if_neg h, if_neg h]
      exact iff_of_false (Set.notMem_empty _) (Set.notMem_empty _)

/-- **A bond of the layers of the walk sequence with its initial site in `𝒪` has the scale `n`.** -/
lemma lbond_scale_of_region {c : LBond (walkSeq S n mw hmw hC)}
    (hc : S.ef (initialFine (walkSeq S n mw hmw hC) c) ∈ S.Ω (n + 1)) : c.1.1 = n := by
  obtain ⟨-, -, hΩ, hn1, -⟩ := c.property
  have hy : c.1.2.1 ∈ S.Ω (n + 1) := by
    have e : S.ef (initialFine (walkSeq S n mw hmw hC) c) = c.1.2.1 := ef_initialFine (walkSeq S n mw hmw hC) c
    rwa [e] at hc
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · apply hn1
    have e : (walkSeq S n mw hmw hC).Ω (c.1.1 + 1) = S.Ω (c.1.1 + 1) := by
      rw [walkSeq_Ω, oldSeq_Ω_le S (by omega)]
    rw [e]
    exact S.Ω_anti (by omega) hy
  · have e : (walkSeq S n mw hmw hC).Ω c.1.1 = ∅ := by
      rw [walkSeq_Ω, oldSeq_Ω_gt S hgt]
      rfl
    rw [e] at hΩ
    rcases hΩ with h | h <;> exact absurd h (Set.notMem_empty _)

/-- **A site of `𝒪` on the lattice of the scale `n` carries the bonds of the layer `n`.** -/
lemma isLayerBond_of_region (hn : n ≤ S.k) {x : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
    (hx : S.ef x ∈ S.Ω (n + 1)) (hlat : InLat S.L n x) (μ : Fin 4) :
    IsLayerBond (walkSeq S n mw hmw hC) (n, (walkSeq S n mw hmw hC).ef x, μ) := by
  have e0 : (walkSeq S n mw hmw hC).Ω (n + 1) = ∅ := by
    rw [walkSeq_Ω, oldSeq_Ω_gt S (Nat.lt_succ_self _)]
    rfl
  refine ⟨hn, (walkSeq S n mw hmw hC).ef_mem_TL_of hlat, Or.inl ?_, ?_, ?_⟩
  · have e : (walkSeq S n mw hmw hC).Ω n = S.Ω n := by rw [walkSeq_Ω, oldSeq_Ω_le S le_rfl]
    rw [e]
    exact S.Ω_anti (Nat.le_succ _) hx
  · rw [e0]; exact Set.notMem_empty _
  · rw [e0]; exact Set.notMem_empty _

end Region

namespace WGrid

open SequenceIndex BlockFormDirichlet.LayerBump Blocks

/-- **The bundled setting of two step settings with a grid map whose domains correspond on its domain** (the
hypotheses of `lem:walk-locality-layers` there), with the radii of the proofs chosen and the size conditions derived
from the block size. -/
def ofCorr (S S' : SeqDom) (n : ℕ) (hn : n < S.k) (hk : S'.k = S.k) (hL : S'.L = S.L) (mw : ℕ)
    (hmw : mw ≤ (oldSeq S n).mM) (hmw' : mw ≤ (oldSeq S' n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hC' : RetainedBaseCells (oldSeq S' n) mw) (hR4 : 4 ≤ S.R) (hR4' : 4 ≤ S'.R)
    (hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
    (hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
    (hM' : 12 ≤ (walkSeq S' n mw hmw' hC').L ^ (walkSeq S' n mw hmw' hC').mM)
    (hR' : 12 * (walkSeq S' n mw hmw' hC').L ≤ (walkSeq S' n mw hmw' hC').R)
    {ΩD : Set (Tor (ellT S.L S.mT))} {ΩD' : Set (Tor (ellT S'.L S'.mT))} (hWd : S.IsWide ΩD) (hWd' : S'.IsWide ΩD')
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) (hD' : GridDirichlet (walkSeq S' n mw hmw' hC') hM' hR' ΩD')
    (X : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
    (τ : GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw hmw' hC') n X)
    (hcorr : τ.LayersCorr) (hOcorr : ∀ x ∈ X, S'.ef (τ.map x) ∈ S'.Ω (n + 1) ↔ S.ef x ∈ S.Ω (n + 1))
    (hDcorr : ∀ x ∈ X, S'.ef (τ.map x) ∈ ΩD' ↔ S.ef x ∈ ΩD)
    (hDstep : ∀ x ∈ X, ∀ μ : Fin 4, S'.ef (τ.map x + unit _ (τ.σ μ)) ∈ ΩD' ↔ S.ef (x + unit _ μ) ∈ ΩD) (e m' : ℕ)
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw hmw hC).mM) (heM' : e + 1 ≤ (walkSeq S' n mw hmw' hC').mM)
    (RW : ℕ) (hRW : 30 ≤ RW) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    (hT : 10 * S.L ^ S.mM < S.L ^ S.mT) (hsz' : (20 + 2 * RW) * S'.L * S'.L ^ mw ≤ S'.L ^ S'.mM)
    (hT' : 10 * S'.L ^ S'.mM < S'.L ^ S'.mT) (hL5 : 5 ≤ S.L) (hmw4 : 4 ≤ mw)
    (hpu : ∀ (q : Cube (walkSeq S n mw hmw hC) hM hR), (toDomainsDirichlet _ hM hR hD).InD q →
      (q.1 : ℕ) ≤ n → (∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (mkρB S.L mw (q.1 : ℕ) e : ℤ)) →
        LatticePaths.ofs (ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q) w ∈ X) →
      ∀ z ∈ X, z ∈ enl q 0 → hWDir (walkSeq S' n mw hmw' hC') hM' hR' hD'
        (τ.cubeMap (hM' := hM') (hR' := hR') hk q) (τ.map z) = hWDir (walkSeq S n mw hmw hC) hM hR hD q z)
    (hlb : ∀ c : LBond (walkSeq S n mw hmw hC), initialFine (walkSeq S n mw hmw hC) c ∈ X →
      IsLayerBond (walkSeq S' n mw hmw' hC')
        (c.1.1, (walkSeq S' n mw hmw' hC').ef (τ.map (initialFine (walkSeq S n mw hmw hC) c)), τ.σ c.1.2.2))
    (hlb' : ∀ (c' : LBond (walkSeq S' n mw hmw' hC')) (w : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      w ∈ X → initialFine (walkSeq S' n mw hmw' hC') c' = τ.map w →
      IsLayerBond (walkSeq S n mw hmw hC) (c'.1.1, (walkSeq S n mw hmw hC).ef w, τ.σ.symm c'.1.2.2)) : WGrid :=
  have heMw : e + 1 ≤ mw := heM
  have hN0 : SequenceAverages.N0 (walkSeq S n mw hmw hC) = 2 * S.L ^ (S.mT + S.k) :=
    SequenceAverages.N0_eq (walkSeq S n mw hmw hC)
  have hN0' : SequenceAverages.N0 (walkSeq S' n mw hmw' hC') = 2 * S.L ^ (S'.mT + S.k) := by
    rw [SequenceAverages.N0_eq (walkSeq S' n mw hmw' hC'), show (walkSeq S' n mw hmw' hC').L = S.L from hL,
      show (walkSeq S' n mw hmw' hC').k = S.k from hk]
    rfl
  have hb : ∀ m, m ≤ RW + 10 → (m + 1) * S.L ^ (mw + n) + 1 ≤ S.L ^ (S.mT + S.k) := fun m hm =>
    box_half_size S.Lpos le_rfl hn.le hm hsz hT
  have hb' : ∀ m, m ≤ RW + 10 → (m + 1) * S.L ^ (mw + n) + 1 ≤ S.L ^ (S'.mT + S.k) := fun m hm => by
    have h := box_half_size (m := m) (j := n) (k := S'.k) S'.Lpos le_rfl (by rw [hk]; exact hn.le) hm hsz' hT'
    rw [hL, hk] at h
    exact h
  have h40 := hb 39 (by omega)
  have h40' := hb' 39 (by omega)
  have hρ := mkρB_le (n := n) hL5 heMw
  have hRle := mkR_le (n := n) hL5 (by omega : 2 ≤ mw)
  have hkn : n ≤ S.k := hn.le
  have hkn' : n ≤ S'.k := by rw [hk]; exact hn.le
  have hNk : (walkSeq S n mw hmw hC).L ^ n ∣ SequenceAverages.N0 (walkSeq S n mw hmw hC) := by
    rw [SequenceAverages.N0_eq]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (hkn.trans (Nat.le_add_left _ _))) _
  have hNk' : (walkSeq S n mw hmw hC).L ^ n ∣ SequenceAverages.N0 (walkSeq S' n mw hmw' hC') := by
    rw [SequenceAverages.N0_eq, show (walkSeq S' n mw hmw' hC').L = (walkSeq S n mw hmw hC).L from hL]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (hkn'.trans (Nat.le_add_left _ _))) _
  have hMk : (walkSeq S n mw hmw hC).L ^ n ∣
      (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mM + n + 1) := pow_dvd_pow _ (by omega)
  { S := S, S' := S', n := n, hn := hn, hn' := by rw [hk]; exact hn, hk := hk, hL := hL, hjk := hn, mw := mw,
    hmw := hmw, hmw' := hmw', hC := hC, hC' := hC', hR4 := hR4, hR4' := hR4',
    hMw := calc 80 * S.L ^ (mw + 1) = 80 * S.L * S.L ^ mw := by ring
        _ ≤ (20 + 2 * RW) * S.L * S.L ^ mw := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ ≤ S.L ^ S.mM := hsz
    hMw' := calc 80 * S'.L ^ (mw + 1) = 80 * S'.L * S'.L ^ mw := by ring
        _ ≤ (20 + 2 * RW) * S'.L * S'.L ^ mw := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ ≤ S'.L ^ S'.mM := hsz'
    hmw4 := hmw4, hM := hM, hR := hR, hM' := hM', hR' := hR', ΩD := ΩD, ΩD' := ΩD', hWd := hWd, hWd' := hWd',
    hD := hD, hD' := hD', hDcorr := hDcorr, hDstep := hDstep, X := X, τ := τ,
    hcorr := hcorr
    hOcorr := hOcorr
    hsm := by rw [hN0]; omega
    hsm' := by rw [hN0']; omega
    hsm40 := by rw [hN0]; omega
    hsm40' := by rw [hN0']; omega
    e := e, m' := m', hme := hme, heM := heM, heM' := heM',
    ρB := fun j => mkρB S.L mw j e, Rd := fun j => mkRd S.L mw j e, R := fun j => mkR S.L j,
    hρB := fun j _ => by
      have hRj := mkR_le (n := j) hL5 (by omega : 2 ≤ mw)
      have : mkRd S.L mw j e + mkR S.L j ≤ mkρB S.L mw j e := by unfold mkρB; omega
      exact_mod_cast this
    hρB3 := fun j _ => by
      have : 3 * S.L ^ (mw + j) ≤ mkρB S.L mw j e := by unfold mkρB mkRd; omega
      exact_mod_cast this
    hρB9 := fun j _ => by
      have : 9 * S.L ^ (mw + j) ≤ mkρB S.L mw j e := by unfold mkρB mkRd; omega
      exact_mod_cast this
    hρB10 := fun j _ => by exact_mod_cast mkρB_le (n := j) hL5 heMw
    hNB := fun j hj => by
      have hρj := mkρB_le (n := j) hL5 heMw
      have hPj : S.L ^ (mw + j) ≤ S.L ^ (mw + n) := Nat.pow_le_pow_right S.Lpos (by omega)
      have : 4 * mkρB S.L mw j e < SequenceAverages.N0 (walkSeq S n mw hmw hC) := by rw [hN0]; omega
      exact_mod_cast this
    hNB' := fun j hj => by
      have hρj := mkρB_le (n := j) hL5 heMw
      have hPj : S.L ^ (mw + j) ≤ S.L ^ (mw + n) := Nat.pow_le_pow_right S.Lpos (by omega)
      have : 4 * mkρB S.L mw j e < SequenceAverages.N0 (walkSeq S' n mw hmw' hC') := by rw [hN0']; omega
      exact_mod_cast this
    hRR := fun j _ j' hj' => by
      have hodd := Blocks.two_half_add_one S.L_odd j'
      have hw := radW_le (SequenceAverages.hS S) (by have := SequenceAverages.L_eq S; omega) j'
      rw [← SequenceAverages.L_eq S] at hw
      have hpow : S.L ^ j' ≤ S.L ^ (j + 1) := Nat.pow_le_pow_right S.Lpos hj'
      have : 2 * Blocks.half S.L j' + radW (SequenceAverages.hS S) j' + 1 ≤ mkR S.L j := by unfold mkR; omega
      exact_mod_cast this
    hsmall := fun q hj hqn => by
      rw [cubeSpec_rho0 _ e m' hme heM q hj rfl]
      refine small_of S.L S.k S.mT (q.1 : ℕ) m' _ S.Lpos ?_
      have h1 := five_Len_le (n := (q.1 : ℕ)) hL5 heMw
      have h2 := sum_part_le (n := (q.1 : ℕ)) (e := e) (L := S.L) hL5
      have h3 : S.L ^ m' * S.L ^ ((q.1 : ℕ) + 1) ≤ S.L ^ (e + (q.1 : ℕ)) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right S.Lpos (by omega)
      have hPq : S.L ^ (mw + (q.1 : ℕ)) ≤ S.L ^ (mw + n) := Nat.pow_le_pow_right S.Lpos (by omega)
      have h6 := hb 5 (by omega)
      show 2 * (5 * S.L ^ (mw + (q.1 : ℕ)) + 2 * S.L ^ e * ∑ i ∈ Finset.range (q.1 : ℕ), S.L ^ i) +
        S.L ^ m' * S.L ^ ((q.1 : ℕ) + 1) ≤ 2 * S.L ^ (S.mT + S.k)
      omega
    hsmall' := fun q hj hqn => by
      rw [cubeSpec_rho0 _ e m' hme heM q hj rfl, show ellT S'.L S'.mT = ellT S.L S'.mT by rw [hL]]
      refine small_of S.L S.k S'.mT (q.1 : ℕ) m' _ S.Lpos ?_
      have h1 := five_Len_le (n := (q.1 : ℕ)) hL5 heMw
      have h2 := sum_part_le (n := (q.1 : ℕ)) (e := e) (L := S.L) hL5
      have h3 : S.L ^ m' * S.L ^ ((q.1 : ℕ) + 1) ≤ S.L ^ (e + (q.1 : ℕ)) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right S.Lpos (by omega)
      have hPq : S.L ^ (mw + (q.1 : ℕ)) ≤ S.L ^ (mw + n) := Nat.pow_le_pow_right S.Lpos (by omega)
      have h6 := hb' 5 (by omega)
      show 2 * (5 * S.L ^ (mw + (q.1 : ℕ)) + 2 * S.L ^ e * ∑ i ∈ Finset.range (q.1 : ℕ), S.L ^ i) +
        S.L ^ m' * S.L ^ ((q.1 : ℕ) + 1) ≤ 2 * S.L ^ (S'.mT + S.k)
      omega
    hRd := fun q hj _ => by
      rw [cubeSpec_rho0 _ e m' hme heM q hj rfl]
      exact rd_of S.L S.k _
    hpu := hpu, hlb := hlb, hlb' := hlb' }

/-- **The bundled setting of two step settings with a grid map** (`def:grid-maps`), with the radii of the proofs
chosen and the size conditions derived from the block size. -/
def ofSetting (S S' : SeqDom) (n : ℕ) (hn : n < S.k) (hk : S'.k = S.k) (hL : S'.L = S.L) (mw : ℕ)
    (hmw : mw ≤ (oldSeq S n).mM) (hmw' : mw ≤ (oldSeq S' n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hC' : RetainedBaseCells (oldSeq S' n) mw) (hR4 : 4 ≤ S.R) (hR4' : 4 ≤ S'.R)
    (hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
    (hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
    (hM' : 12 ≤ (walkSeq S' n mw hmw' hC').L ^ (walkSeq S' n mw hmw' hC').mM)
    (hR' : 12 * (walkSeq S' n mw hmw' hC').L ≤ (walkSeq S' n mw hmw' hC').R)
    {ΩD : Set (Tor (ellT S.L S.mT))} {ΩD' : Set (Tor (ellT S'.L S'.mT))} (hWd : S.IsWide ΩD) (hWd' : S'.IsWide ΩD')
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) (hD' : GridDirichlet (walkSeq S' n mw hmw' hC') hM' hR' ΩD')
    (X : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
    (τ : GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw hmw' hC') n X)
    (hO : ∀ x ∈ X, S.ef x ∈ S.Ω (n + 1)) (hO' : ∀ x ∈ X, S'.ef (τ.map x) ∈ S'.Ω (n + 1)) (e m' : ℕ)
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw hmw hC).mM) (heM' : e + 1 ≤ (walkSeq S' n mw hmw' hC').mM)
    (RW : ℕ) (hRW : 30 ≤ RW) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    (hT : 10 * S.L ^ S.mM < S.L ^ S.mT) (hsz' : (20 + 2 * RW) * S'.L * S'.L ^ mw ≤ S'.L ^ S'.mM)
    (hT' : 10 * S'.L ^ S'.mM < S'.L ^ S'.mT) (hL5 : 5 ≤ S.L) (hmw4 : 4 ≤ mw) : WGrid :=

  have heMw : e + 1 ≤ mw := heM
  have hN0 : SequenceAverages.N0 (walkSeq S n mw hmw hC) = 2 * S.L ^ (S.mT + S.k) :=
    SequenceAverages.N0_eq (walkSeq S n mw hmw hC)
  have hN0' : SequenceAverages.N0 (walkSeq S' n mw hmw' hC') = 2 * S.L ^ (S'.mT + S.k) := by
    rw [SequenceAverages.N0_eq (walkSeq S' n mw hmw' hC'), show (walkSeq S' n mw hmw' hC').L = S.L from hL,
      show (walkSeq S' n mw hmw' hC').k = S.k from hk]
    rfl
  have hb : ∀ m, m ≤ RW + 10 → (m + 1) * S.L ^ (mw + n) + 1 ≤ S.L ^ (S.mT + S.k) := fun m hm =>
    box_half_size S.Lpos le_rfl hn.le hm hsz hT
  have hb' : ∀ m, m ≤ RW + 10 → (m + 1) * S.L ^ (mw + n) + 1 ≤ S.L ^ (S'.mT + S.k) := fun m hm => by
    have h := box_half_size (m := m) (j := n) (k := S'.k) S'.Lpos le_rfl (by rw [hk]; exact hn.le) hm hsz' hT'
    rw [hL, hk] at h
    exact h
  have h40 := hb 39 (by omega)
  have h40' := hb' 39 (by omega)
  have hρ := mkρB_le (n := n) hL5 heMw
  have hRle := mkR_le (n := n) hL5 (by omega : 2 ≤ mw)
  have hcorr := layersCorr_of_region S S' mw hmw hmw' hC hC' τ hO hO'
  have hkn : n ≤ S.k := hn.le
  have hkn' : n ≤ S'.k := by rw [hk]; exact hn.le
  have hNk : (walkSeq S n mw hmw hC).L ^ n ∣ SequenceAverages.N0 (walkSeq S n mw hmw hC) := by
    rw [SequenceAverages.N0_eq]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (hkn.trans (Nat.le_add_left _ _))) _
  have hNk' : (walkSeq S n mw hmw hC).L ^ n ∣ SequenceAverages.N0 (walkSeq S' n mw hmw' hC') := by
    rw [SequenceAverages.N0_eq, show (walkSeq S' n mw hmw' hC').L = (walkSeq S n mw hmw hC).L from hL]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ (hkn'.trans (Nat.le_add_left _ _))) _
  have hMk : (walkSeq S n mw hmw hC).L ^ n ∣
      (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mM + n + 1) := pow_dvd_pow _ (by omega)
  haveI : Fact (S.IsWide ΩD) := ⟨hWd⟩
  haveI : Fact (S'.IsWide ΩD') := ⟨hWd'⟩
  ofCorr S S' n hn hk hL mw hmw hmw' hC hC' hR4 hR4' hM hR hM' hR' hWd hWd' hD hD' X τ
    (layersCorr_of_region S S' mw hmw hmw' hC hC' τ hO hO')
    (fun x hx => iff_of_true (hO' x hx) (hO x hx))
    (fun x hx => iff_of_true (mem_of_isWide hWd' (hO' x hx)).1 (mem_of_isWide hWd (hO x hx)).1)
    (fun x hx μ => iff_of_true ((mem_of_isWide hWd' (hO' x hx)).2 _) ((mem_of_isWide hWd (hO x hx)).2 μ)) e m' hme heM heM' RW hRW hsz hT hsz' hT' hL5 hmw4
  (fun q hq hqn hbox z hzX hz => by
      -- in the region `𝒪` a cube of `𝒟` inside `X` has the level `n`
      have hρq : 3 * S.L ^ (mw + (q.1 : ℕ)) ≤ mkρB S.L mw (q.1 : ℕ) e := by unfold mkρB mkRd; omega
      have hρqz : 3 * ((S.L ^ (mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ (mkρB S.L mw (q.1 : ℕ) e : ℤ) := by exact_mod_cast hρq
      have hP0 : (0 : ℤ) ≤ ((S.L ^ (mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
      have h0 : enl q 0 ⊆ X := fun y hy => by
        rw [ofs_vma (ciSite q) y]
        refine hbox _ fun i => (abs_vma_enl_zero q hy i).trans ?_
        show ((S.L ^ (mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ (mkρB S.L mw (q.1 : ℕ) e : ℤ)
        omega
      have hlev := level_eq_of_inD (hM := hM) (hR := hR) S hn mw hmw hC hR4 hD q hq (hO _ (h0 (ciSite_mem_enl q 0)))
      refine hWDir_map_near (hM := hM) (hR := hR) (hM' := hM') (hR' := hR') S S' hn (by rw [hk]; exact hn) hk hL mw hmw hmw' hC hC' hR4 hR4' hD
        hD' τ hcorr
        (fun x hx => iff_of_true (mem_of_isWide hWd' (hO' x hx)).1 (mem_of_isWide hWd (hO x hx)).1) (by rw [hN0]; omega) (by rw [hN0']; omega) q hqn (h0 (refSite_mem_enl q 0))
        (h0 (ciSite_mem_enl q 0)) (fun w hw => hbox w fun i => (hw i).trans ?_) hzX hz
      rw [show S.L ^ (mw + n) = S.L ^ (mw + (q.1 : ℕ)) by rw [hlev]]
      exact hρqz)
  (fun c hc => by
      have hsc : c.1.1 = n := lbond_scale_of_region S mw hmw hC (hO _ hc)
      have hlat : InLat (walkSeq S n mw hmw hC).L n (initialFine (walkSeq S n mw hmw hC) c) := by
        have := initialFine_inLat (walkSeq S n mw hmw hC) c
        have hsc' : c.scale = n := hsc
        rwa [hsc'] at this
      have hlat' := τ.inLat_map rfl hMk hNk hNk' hL hc hlat
      rw [hsc]
      exact isLayerBond_of_region S' mw hmw' hC' hkn' (hO' _ hc) hlat' (τ.σ c.1.2.2))
  (fun c' w hw he => by
      have hsc : c'.1.1 = n := lbond_scale_of_region S' mw hmw' hC' (by
        rw [he]; exact hO' w hw)
      have hlat' : InLat (walkSeq S' n mw hmw' hC').L n (τ.map w) := by
        have := initialFine_inLat (walkSeq S' n mw hmw' hC') c'
        have hsc' : c'.scale = n := hsc
        rwa [hsc', he] at this
      have hlat := τ.inLat_of_map rfl hMk hNk hNk' hL hw hlat'
      rw [hsc]
      exact isLayerBond_of_region S mw hmw hC hkn (hO w hw) hlat (τ.σ.symm c'.1.2.2))

/-- **`ρ_B ≥ R_d + 2M_wa_n`** (the hypothesis `hρd` of the transports) in a bundled setting with the radii of
`ofSetting`. -/
lemma hρd_of (G : WGrid) (hρB : ∀ j, G.ρB j = mkρB G.S.L G.mw j G.e) (hRd : ∀ j, G.Rd j = mkRd G.S.L G.mw j G.e) :
    ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j := fun j _ => by
  rw [hρB, hRd]; unfold mkρB; push_cast
  have : (0 : ℤ) ≤ ((G.S.L : ℤ) ^ (G.mw + j)) := by positivity
  linarith

/-- `h ≥ 2` (`hS T = (L - 1)/2`) for `L ≥ 5`. -/
lemma hL5_of (G : WGrid) (hL5 : 5 ≤ G.S.L) : 2 ≤ SequenceAverages.hS G.T := by
  have := SequenceAverages.L_eq G.T
  have h : G.T.L = G.S.L := rfl
  omega

end WGrid

end GridMaps
end CoreLean
