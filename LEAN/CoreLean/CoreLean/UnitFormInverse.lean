module

public import CoreLean.UnitFormFamilies
public import CoreLean.BlockInverseWalksFinal

@[expose] public section

/-! # `lem:unit-form-walks`, (UF5): the block inverse on the unit lattice

BALABAN_CORE.tex, proof of `lem:unit-form-walks`, "The block inverse on the unit lattice": the operators
`a_n²1_{𝖻(𝒪)}𝒴'_κ1_{𝖻(𝒪)}`, with the walks and numbers of the family of `Y^{-1}` (`lem:block-inverse-walks`(iv), the
constants `(C_inv, -2, θ_Γ/8)`), form a family with the constants `(C_inv, 0, θ_Γ/8)`: their block norms vanish at the
points which are not the first end of a bond of `𝖻(𝒪)`, and at the others, whose spacing is `a_n`, the factor `a_n²`
cancels the factor `a_{j(y)}^{-2}`; (W2) and (W3) are those of the family of `Y^{-1}`.

* `walkFamily_diag`: a family of walk terms on the data composed on both sides with operators which act bond by bond,
  are bounded by `k_l a^q` and `k_r`, read and write bond by bond, and commute with the gauge action, is a family with
  the constants `(k_lk_rB, p + q, δ)`. Here the operator at the right is `π1_{𝖻(𝒪)}` (the repaired inverse is that of
  `Y + Σ𝒵` on the data, applied after `π`, `firstOp_zero_eq`), with `k_r = 2 + √N`, and the operator at the left is
  `a_n²1_{𝖻(𝒪)}`, with `k_l = L²`, `q = 2` (`a_c ≤ La_{j(c₋)}`, `ac_le_L_mul`). -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **The block norm after an operator acting bond by bond**: `[Dg]_y ≤ k a_y^q [g]_y` if `‖(Dg)(c)‖ ≤ k a_{c₋}^q ‖g(c)‖`. -/
lemma blk_diag_le [NeZero N] (U : Config N (SequenceAverages.N0 S)) (D : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    {k : ℝ} (hk : 0 ≤ k) (q : ℤ)
    (hD' : ∀ g c, ‖D g c‖ ≤ k * vectorBlockSpacing S (layerInitialCenter c).1 ^ q * ‖g c‖)
    (g : LBond S → Mat) (y : WalkLocal.Bp S) :
    (dataKind S).blk U (D g) y ≤ k * vectorBlockSpacing S y.1 ^ q * (dataKind S).blk U g y := by
  have hsp : 0 ≤ k * vectorBlockSpacing S y.1 ^ q := mul_nonneg hk (zpow_pos (vectorBlockSpacing_pos S _) q).le
  refine dataKind_blk_le S U _ y (fun c hc => ?_) (mul_nonneg hsp (dataKind_blk_nonneg S U g y))
  have h1 := hD' g c
  rw [hc] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (le_csSup (dataKind_blk_bdd S g y) ⟨c, hc, rfl⟩) hsp)

open scoped Classical in
/-- **A family of walk terms on the data composed with operators acting bond by bond** is a family. -/
theorem walkFamily_diag [NeZero N] {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K)
    (Dl Dr : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) {kl kr : ℝ} (hkl : 0 ≤ kl) (hkr : 0 ≤ kr) (q : ℤ)
    (hDl : ∀ g c, ‖Dl g c‖ ≤ kl * vectorBlockSpacing S (layerInitialCenter c).1 ^ q * ‖g c‖)
    (hDr : ∀ f c, ‖Dr f c‖ ≤ kr * ‖f c‖)
    (hDr_rest : ∀ (X : Set (Site (SequenceAverages.N0 S))) f,
      Dr ((dataKind S).rest X f) = (dataKind S).rest X (Dr f))
    (hDl_cov : ∀ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.complexified) →
      ∀ g, Dl ((dataKind S).act u g) = (dataKind S).act u (Dl g))
    (hDr_cov : ∀ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.complexified) →
      ∀ f, Dr ((dataKind S).act u f) = (dataKind S).act u (Dr f)) :
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (kl * kr * B) (q + p) δ ω (fun ι => kl * kr * b ι)
      (fun ι Φ => Dl.comp ((K ι Φ).comp Dr)) := by
  have hDr' : ∀ f c, ‖Dr f c‖ ≤ kr * vectorBlockSpacing S (layerInitialCenter c).1 ^ (0 : ℤ) * ‖f c‖ :=
    fun f c => by rw [zpow_zero, mul_one]; exact hDr f c
  refine ⟨fun ι => mul_nonneg (mul_nonneg hkl hkr) (hK.b_nonneg ι), fun ι Φ hΦ f => ?_,
    fun ι Φ hΦ f y hy => ?_, fun ι Φ hΦ f y hy => ?_, fun ι Φ Φ' h => ?_, fun ι U v W _ _ φ hv hΦ => ?_,
    fun ι Φ u hu hΦ hΦ' f => ?_, fun q' r s hs => ?_⟩
  · show Dl (K ι Φ (Dr f)) = Dl (K ι Φ (Dr _))
    rw [hDr_rest, ← hK.reads_last ι Φ hΦ]
  · refine le_antisymm ?_ (dataKind_blk_nonneg S Φ.U _ y)
    have h1 := blk_diag_le Φ.U Dl hkl q hDl (K ι Φ (Dr f)) y
    rw [hK.vanishes_first ι Φ hΦ (Dr f) y hy, mul_zero] at h1
    exact h1
  · have h1 := blk_diag_le Φ.U Dl hkl q hDl (K ι Φ (Dr f)) y
    have h2 := hK.bound ι Φ hΦ (Dr f) y hy
    have hsq : 0 ≤ kl * vectorBlockSpacing S y.1 ^ q :=
      mul_nonneg hkl (zpow_pos (vectorBlockSpacing_pos S _) q).le
    have hsp : 0 < vectorBlockSpacing S y.1 := vectorBlockSpacing_pos S _
    have h3 : ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
        Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * (dataKind S).blk Φ.U (Dr f) y' ≤
        kr * ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
          Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * (dataKind S).blk Φ.U f y' := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y' _ => ?_
      have h4 := blk_diag_le Φ.U Dr hkr 0 hDr' f y'
      rw [zpow_zero, mul_one] at h4
      have he := (Real.exp_pos (-(δ * (ω ι).dist y.1 y'.1))).le
      calc Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * (dataKind S).blk Φ.U (Dr f) y'
          ≤ Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * (kr * (dataKind S).blk Φ.U f y') :=
            mul_le_mul_of_nonneg_left h4 he
        _ = _ := by ring
    have hb := hK.b_nonneg ι
    have hpz : 0 ≤ vectorBlockSpacing S y.1 ^ p := (zpow_pos hsp p).le
    calc (dataKind S).blk Φ.U (Dl ((K ι Φ) (Dr f))) y
        ≤ kl * vectorBlockSpacing S y.1 ^ q * (dataKind S).blk Φ.U (K ι Φ (Dr f)) y := h1
      _ ≤ kl * vectorBlockSpacing S y.1 ^ q * (b ι * vectorBlockSpacing S y.1 ^ p *
          ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
            Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * (dataKind S).blk Φ.U (Dr f) y') :=
          mul_le_mul_of_nonneg_left h2 hsq
      _ ≤ kl * vectorBlockSpacing S y.1 ^ q * (b ι * vectorBlockSpacing S y.1 ^ p *
          (kr * ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
            Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * (dataKind S).blk Φ.U f y')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (mul_nonneg hb hpz)) hsq
      _ = kl * kr * b ι * vectorBlockSpacing S y.1 ^ (q + p) *
          ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
            Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * (dataKind S).blk Φ.U f y' := by
          rw [zpow_add₀ hsp.ne']
          ring
  · show Dl.comp ((K ι Φ).comp Dr) = Dl.comp ((K ι Φ').comp Dr)
    rw [hK.local_quad ι Φ Φ' h]
  · have h1 := hK.holo ι U v φ hv hΦ
    exact analyticAt_comp_clm analyticAt_const (analyticAt_comp_clm h1 analyticAt_const)
  · show Dl (K ι (Φ.gauge u) (Dr ((dataKind S).act u f))) = (dataKind S).act u (Dl (K ι Φ (Dr f)))
    rw [hDr_cov u hu, hK.covariant ι Φ u hu hΦ hΦ', hDl_cov u hu]
  · have h := hK.majorant q' r s hs
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h (mul_nonneg hkl hkr)

/-- `‖πX‖ ≤ (2 + √N)‖X‖`. -/
lemma norm_piProj_le [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Mat) :
    ‖piProj hG X‖ ≤ (2 + Real.sqrt N) * ‖X‖ := by
  have h := norm_sub_proj_le hG X
  have h2 : ‖piProj hG X‖ ≤ ‖X‖ + ‖X - piProj hG X‖ := by
    have := norm_sub_le X (X - piProj hG X)
    rwa [sub_sub_cancel] at this
  have : 0 ≤ ‖X‖ := norm_nonneg _
  linarith

open scoped Classical in
/-- **The family `a_n²1_{𝖻(𝒪)}𝒴'_κπ1_{𝖻(𝒪)}`** (`lem:unit-form-walks`, the block inverse on the unit lattice): a family
of the inverse of `Y + Σ𝒵` with the exponent `-2`, composed with `π1_{𝖻(𝒪)}` at the right and `a_n²1_{𝖻(𝒪)}` at the
left, is a family with the exponent `0` and the numbers multiplied by `L²(2 + √N)` (`walkFamily_diag`: `‖πX‖ ≤ (2 +
√N)‖X‖`, `a_n = a_c ≤ La_{j(c₋)}` at the bonds of `𝖻(𝒪)`, `π` commutes with `Ad_{G^c}`). -/
theorem inv_layer_family [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {n : ℕ} (mw : ℕ)
    (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
    {hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD} {RW : ℕ}
    (hRMT : 2 * ((walkSeq S n mw hmw hC).L : ℝ) ≤
      (((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ))
    (hRM1 : (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R *
      (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
    {𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)} {B δ : ℝ} {J : Type*}
    {ω : J → RWalk hD RW} {b : J → ℝ}
    {K : J → Quad (walkSeq S n mw hmw hC) N →
      (LBond (walkSeq S n mw hmw hC) → Mat) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Mat)}
    (hK : IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔 B (-2) δ ω b K) :
    IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔
      ((S.L : ℝ) ^ 2 * (2 + Real.sqrt N) * B) 0 δ ω (fun j => (S.L : ℝ) ^ 2 * (2 + Real.sqrt N) * b j)
      (fun j Φ => ((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n)).comp
        ((K j Φ).comp ((projD hG (walkSeq S n mw hmw hC)).comp (restrS S n (bO S n))))) := by
  have hL2 : (0 : ℝ) ≤ (S.L : ℝ) ^ 2 := by positivity
  have hpi : (0 : ℝ) ≤ 2 + Real.sqrt N := by positivity
  have restrS_apply : ∀ (f : LBond (walkSeq S n mw hmw hC) → Mat) (c : LBond (walkSeq S n mw hmw hC)),
      restrS S n (bO S n) f c = if ∃ b ∈ bO S n,
        ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 then f c else 0 :=
    fun f c => WalkFamilies.restrS_apply (S := S) (n := n) (bO S n) f c
  have hp0 : piProj hG (0 : Mat) = 0 := by simpa using proj_smul hG 0 (0 : Mat)
  have h := walkFamily_diag hK ((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n))
    ((projD hG (walkSeq S n mw hmw hC)).comp (restrS S n (bO S n))) hL2 hpi 2 ?_ ?_ ?_ ?_ ?_
  · have e : (2 : ℤ) + -2 = 0 := by norm_num
    rw [e] at h
    exact h
  · -- the left factor: `a_n² ≤ L²a_{j(c₋)}²` at the bonds of `𝖻(𝒪)`
    intro g c
    show ‖(((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n) g c‖ ≤ _
    rw [restrS_apply]
    split_ifs with hc
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsc : c.1.1 = n := by
        obtain ⟨b, -, hb⟩ := hc
        rw [← hb]
      have hac : c.ac = sp S.L S.k n := by
        show sp S.L S.k c.1.1 = sp S.L S.k n
        rw [hsc]
      have h1 := ac_le_L_mul hRMT c
      rw [hac] at h1
      have hcm : cm c = (layerInitialCenter c).1 := (layerInitialCenter_val _ hRM1 c).symm
      rw [hcm] at h1
      have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
      have h2 : sp S.L S.k n ^ 2 ≤ (S.L : ℝ) ^ 2 * vectorBlockSpacing _ (layerInitialCenter c).1 ^ (2 : ℤ) := by
        rw [zpow_two, ← sq, ← mul_pow]
        exact pow_le_pow_left₀ hsp.le h1 2
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    · rw [smul_zero, norm_zero]
      have := zpow_pos (vectorBlockSpacing_pos (walkSeq S n mw hmw hC) (layerInitialCenter c).1) 2
      positivity
  · -- the right factor: `‖πX‖ ≤ (2 + √N)‖X‖`
    intro f c
    show ‖piProj hG (restrS S n (bO S n) f c)‖ ≤ _
    rw [restrS_apply]
    split_ifs
    · exact norm_piProj_le hG _
    · rw [hp0, norm_zero]
      positivity
  · intro X f
    funext c
    show piProj hG (restrS S n (bO S n) ((dataKind (walkSeq S n mw hmw hC)).rest X f) c) =
      if LayerBump.initialFine (walkSeq S n mw hmw hC) c ∈ X then piProj hG (restrS S n (bO S n) f c) else 0
    rw [restrS_apply, restrS_apply]
    show piProj hG (if _ then (if LayerBump.initialFine (walkSeq S n mw hmw hC) c ∈ X then f c else 0) else 0) = _
    split_ifs <;> first | rfl | exact hp0
  · intro u hu g
    funext c
    show (((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n) ((dataKind (walkSeq S n mw hmw hC)).act u g) c =
      Ad (u (LayerBump.initialFine (walkSeq S n mw hmw hC) c))
        ((((sp S.L S.k n) ^ 2 : ℝ) : ℂ) • restrS S n (bO S n) g c)
    rw [restrS_apply, restrS_apply, Ad_smul]
    split_ifs
    · rfl
    · simp [Ad]
  · intro u hu f
    funext c
    show piProj hG (restrS S n (bO S n) ((dataKind (walkSeq S n mw hmw hC)).act u f) c) =
      Ad (u (LayerBump.initialFine (walkSeq S n mw hmw hC) c)) (piProj hG (restrS S n (bO S n) f c))
    rw [restrS_apply, restrS_apply]
    split_ifs
    · exact piProj_Ad hG (hu _) _
    · rw [hp0]; simp [Ad]

/-- **The expansion is composed with the operators**: if `Σ_κK_κ = K` at `Φ`, then `Σ_κD_lK_κD_r = D_lKD_r` there. -/
lemma walkExpansion_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {J : Type*}
    {K : J → Quad S N → E →L[ℂ] E} {Φ : Quad S N} {Kop : E →L[ℂ] E} (hK : IsWalkExpansion K Φ Kop)
    (Dl Dr : E →L[ℂ] E) :
    IsWalkExpansion (fun j Φ' => Dl.comp ((K j Φ').comp Dr)) Φ (Dl.comp (Kop.comp Dr)) := fun f =>
  (hK (Dr f)).mapL Dl

end WalkFamilies
end CoreLean

end
