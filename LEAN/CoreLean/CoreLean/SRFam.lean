module

public import CoreLean.BlockInverseIV
public import CoreLean.WilsonLoop.Lattice.GaugeTransform
public import CoreLean.NearDerivComp
public import CoreLean.SRInt

@[expose] public section

/-!
# `lem:square-root-walks`: two elementary families

* `IsWalkFamily.const_smul`: a family multiplied by a scalar `c` with `|c| ≤ A` is a family with the numbers `Ab_ι` and
  the constant `AB`.
* `idFamily`, `isWalkFamily_id`, `isWalkExpansion_id` (the proof of `lem:square-root-walks`, "The identity"): the
  multiplications `h̄_□²` by the squares of the partition of unity on the functions on a set `S` of bonds (`0` off
  `S`), with the walks `((□, 0))` and the numbers `1`, form a family of walk terms on every family of local domains with
  the constants `(1, 0, δ)` for every `δ > 0`: the output of `h̄_□²` vanishes off the bonds with first ends in `□` and
  depends on the input there, `[h̄_□²f]_y ≤ [f]_y`, `d_{((□, 0))}(y, y) = 0` for `y ∈ □̃⁴`; the terms do not depend on
  the quadruple and commute with the adjoint action; the walk `((□, 0))` is the walk of one term. Since
  `Σ_□h̄_□² = 1`, the family is an expansion of the restriction to `S`.
-/

open Filter Topology Metric MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity SmallFieldBlocks SFBounds

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

omit [NeZero N] in
open Classical in
/-- **A family multiplied by a scalar.** -/
lemma IsWalkFamily.const_smul {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂} {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₁ : ∀ U f y, 0 ≤ κ₁.blk U f y) (hκ₂ : κ₂.IsBlockNorm)
    (hact : ∀ u (c : ℂ) g, κ₂.act u (c • g) = c • κ₂.act u g) (c : ℂ) {A : ℝ} (hc : ‖c‖ ≤ A) :
    IsWalkFamily G κ₁ κ₂ 𝔔 (A * B) p δ ω (fun ι => A * b ι) (fun ι Φ => c • K ι Φ) := by
  have hA : 0 ≤ A := (norm_nonneg c).trans hc
  refine
    { b_nonneg := fun ι => mul_nonneg hA (h.b_nonneg ι)
      reads_last := fun ι Φ hΦ f => by
        simp only [smul_apply]; rw [h.reads_last ι Φ hΦ f]
      vanishes_first := fun ι Φ hΦ f y hy => by
        simp only [smul_apply]; rw [hκ₂.smul, h.vanishes_first ι Φ hΦ f y hy, mul_zero]
      bound := fun ι Φ hΦ f y hy => ?_
      local_quad := fun ι Φ Φ' hΦ => by simp only [h.local_quad ι Φ Φ' hΦ]
      holo := fun ι U v {W} _ _ φ hL hadm => (analyticAt_const (v := c)).smul (h.holo ι U v φ hL hadm)
      covariant := fun ι Φ u hu hΦ hΦ' f => by
        simp only [smul_apply]; rw [h.covariant ι Φ u hu hΦ hΦ' f, hact]
      majorant := fun q r s hs => by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (h.majorant q r s hs) hA }
  simp only [smul_apply]
  rw [hκ₂.smul]
  have h1 := h.bound ι Φ hΦ f y hy
  have hS : 0 ≤ WalkLocal.vectorBlockSpacing S y.1 ^ p *
      ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
        Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y' :=
    mul_nonneg (zpow_nonneg (WalkLocal.vectorBlockSpacing_pos S _).le _)
      (Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hκ₁ _ _ _))
  have hb := h.b_nonneg ι
  calc ‖c‖ * κ₂.blk Φ.U (K ι Φ f) y ≤ A * (b ι * WalkLocal.vectorBlockSpacing S y.1 ^ p *
        ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
          Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y') :=
        mul_le_mul hc h1 (hκ₂.nonneg _ _ _) hA
    _ = A * b ι * WalkLocal.vectorBlockSpacing S y.1 ^ p *
        ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
          Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y' := by ring

omit [NeZero N] in
lemma dataKind_act_smul (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (c : ℂ)
    (g : LBond S → Mat) : (dataKind (N := N) S).act u (c • g) = c • (dataKind (N := N) S).act u g := by
  funext x
  simp only [dataKind, Pi.smul_apply, Ad, Matrix.mul_smul, Matrix.smul_mul]

/-! ### The family of the identity -/

variable (hD) in
/-- The walk `((□, 0))` of a cube of the Dirichlet domain. -/
def idWalk (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) : RWalk hD RW where
  cubes := [(q.1, 0)]
  ne := by simp
  mem := fun c hc => by
    rw [List.mem_singleton] at hc
    subst hc
    exact ⟨q.2, Nat.zero_le _⟩
  chain := List.isChain_singleton _

open Classical in
variable (hD) in
/-- **`h̄_□²` on the functions on `S`**: `(h̄_□²f)(c) = h_□(c₋)²f(c)` for `c ∈ S`, `0` off `S`. -/
def idTerm (Sset : Set (LBond S)) (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) : Dat :=
  ContinuousLinearMap.pi fun c => (if c ∈ Sset then ((hWDir S hM hR hD q.1 (cm c) ^ 2 : ℝ) : ℂ) else 0) •
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Mat) c

omit [NeZero N] in
open Classical in
lemma idTerm_apply (Sset : Set (LBond S)) (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q})
    (f : LBond S → Mat) (c : LBond S) :
    idTerm hD Sset q f c = (if c ∈ Sset then ((hWDir S hM hR hD q.1 (cm c) ^ 2 : ℝ) : ℂ) else 0) • f c := rfl

lemma hWDir_mem_Icc (q : Cube S hM hR) (x : Site (SequenceAverages.N0 S)) :
    0 ≤ hWDir S hM hR hD q x ∧ hWDir S hM hR hD q x ≤ 1 :=
  (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)

omit [NeZero N] in
lemma norm_idTerm_le (Sset : Set (LBond S)) (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q})
    (f : LBond S → Mat) (c : LBond S) : ‖idTerm hD Sset q f c‖ ≤ ‖f c‖ := by
  classical
  rw [idTerm_apply, norm_smul]
  have h01 := hWDir_mem_Icc (hD := hD) q.1 (cm c)
  have hc : ‖(if c ∈ Sset then ((hWDir S hM hR hD q.1 (cm c) ^ 2 : ℝ) : ℂ) else 0)‖ ≤ 1 := by
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [h01.1, h01.2]
    · simp
  calc _ ≤ 1 * ‖f c‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = ‖f c‖ := one_mul _

omit [NeZero N] in
lemma idTerm_eq_zero (Sset : Set (LBond S)) (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q})
    (f : LBond S → Mat) {c : LBond S} (hc : cm c ∉ enl q.1 0) : idTerm hD Sset q f c = 0 := by
  classical
  rw [idTerm_apply, hWDir_zero_of_not_mem0 hD hc]
  simp

/-- `d_{((□, 0))}(y, y) = 0` for `y ∈ □̃⁹`. -/
lemma idWalk_dist_self (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q})
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ enl q.1 9) : (idWalk hD (RW := RW) q).dist y y = 0 := by
  refine le_antisymm ?_ (RWalk.dist_nonneg _ y y)
  rw [RWalk.dist_eq]
  refine csInf_le (RWalk.costs_bdd _ y y) ⟨fun _ => y, fun l hl => ?_, ?_⟩
  · simp only [idWalk, List.length_singleton, Nat.lt_one_iff] at hl
    subst hl
    simpa [idWalk] using hy
  · simp [pathCost, idWalk, S.dF_self]

/-- **The family of the identity** (see the module documentation). -/
theorem isWalkFamily_id (hRM : S.L ≤ S.R * S.L ^ S.mM) (Sset : Set (LBond S)) (δ : ℝ) :
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 1 0 δ (idWalk hD (RW := RW)) (fun _ => 1)
      (fun q _ => idTerm hD Sset q) := by
  classical
  have h04 : ∀ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, enl q.1 0 ⊆ enl q.1 4 :=
    fun q => tcube_mono S q.1.1 _ (by omega)
  have h49 : ∀ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}, enl q.1 4 ⊆ enl q.1 9 :=
    fun q => tcube_mono S q.1.1 _ (by omega)
  have hlast : ∀ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      (idWalk hD (RW := RW) q).last = (q.1, 0) := fun q => by simp [RWalk.last, idWalk]
  have hfirst : ∀ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      (idWalk hD (RW := RW) q).first = (q.1, 0) := fun q => by simp [RWalk.first, idWalk]
  refine
    { b_nonneg := fun _ => zero_le_one
      reads_last := fun q Φ _ f => ?_
      vanishes_first := fun q Φ _ f y hy => ?_
      bound := fun q Φ _ f y hy => ?_
      local_quad := fun _ _ _ _ => rfl
      holo := fun q U v {W} _ _ φ _ _ => analyticAt_const
      covariant := fun q Φ u _ _ _ f => ?_
      majorant := fun q' r s hs => ?_ }
  · -- reads the input on `□̃⁴`
    rw [hlast]
    funext c
    show idTerm hD Sset q f c = idTerm hD Sset q _ c
    by_cases hc : cm c ∈ enl q.1 0
    · rw [idTerm_apply, idTerm_apply]
      simp only [dataKind]
      simp only [h04 q hc, ↓reduceIte]
    · rw [idTerm_eq_zero Sset q f hc, idTerm_eq_zero Sset q _ hc]
  · -- vanishes off `□̃⁴`
    rw [hfirst] at hy
    refine le_antisymm (dataKind_blk_le S _ _ y (fun c hc => ?_) le_rfl) (dataKind_blk_nonneg S _ _ _)
    have hcy : cm c = y.1 := by rw [← hc, layerInitialCenter_val S hRM]
    have hc0 : cm c ∉ enl q.1 0 := fun h => hy (by rw [← hcy]; exact h04 q h)
    rw [idTerm_eq_zero Sset q f hc0, norm_zero]
  · -- the bound, by the term `y' = y`
    rw [hfirst] at hy
    rw [hlast]
    simp only [one_mul, zpow_zero]
    have hyy : (idWalk hD (RW := RW) q).dist y.1 y.1 = 0 := idWalk_dist_self q (h49 q hy)
    have hle : (dataKind (N := N) S).blk Φ.U (idTerm hD Sset q f) y ≤ (dataKind (N := N) S).blk Φ.U f y :=
      dataKind_blk_le S _ _ y (fun c hc => (norm_idTerm_le Sset q f c).trans (le_dataKind_blk S Φ.U f hc))
        (dataKind_blk_nonneg S _ _ _)
    refine hle.trans ?_
    have hmem : y ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl q.1 (0 + 4)) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hy⟩
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun y' : WalkLocal.Bp S =>
      Real.exp (-(δ * (idWalk hD (RW := RW) q).dist y.1 y'.1)) * (dataKind (N := N) S).blk Φ.U f y')
      (fun y' _ => mul_nonneg (Real.exp_pos _).le (dataKind_blk_nonneg S _ _ _)) hmem)
    rw [hyy, mul_zero, neg_zero, Real.exp_zero, one_mul]
  · -- covariance
    funext c
    show idTerm hD Sset q _ c = Ad _ (idTerm hD Sset q f c)
    rw [idTerm_apply, idTerm_apply]
    simp only [dataKind]
    split_ifs
    · rw [Ad_smul]
    · simp [Ad]
  · -- the majorant: one term per walk
    have hcard : s.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
      have h1 := hs a ha
      have h2 := hs b hb
      rw [hfirst] at h1 h2
      exact Subtype.ext (congrArg Prod.fst (h1.trans h2.symm))
    simpa using hcard

omit [NeZero N] in
open Classical in
/-- **The family of the identity is an expansion of the restriction to `S`**, where `Σ_□h̄_□² = 1`. -/
theorem isWalkExpansion_id (Sset : Set (LBond S)) (hΩ : ∀ c ∈ Sset, S.ef (cm c) ∈ ΩD) (Φ : Quad S N) :
    IsWalkExpansion (fun q (_ : Quad S N) => idTerm hD Sset q) Φ
      (ContinuousLinearMap.pi fun c => (if c ∈ Sset then (1 : ℂ) else 0) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Mat) c) := fun f => by
  convert hasSum_fintype (fun q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} =>
    idTerm hD Sset q f) using 1
  funext c
  rw [Finset.sum_apply]
  simp only [idTerm_apply, ContinuousLinearMap.pi_apply, smul_apply,
    ContinuousLinearMap.proj_apply]
  by_cases hc : c ∈ Sset
  · simp only [hc, ↓reduceIte, one_smul]
    rw [← Finset.sum_smul]
    have h := hWDir_sum_D hD (hΩ c hc)
    rw [← Complex.ofReal_sum, h, Complex.ofReal_one, one_smul]
  · simp [hc]

end WalkFamilies
end CoreLean

end
