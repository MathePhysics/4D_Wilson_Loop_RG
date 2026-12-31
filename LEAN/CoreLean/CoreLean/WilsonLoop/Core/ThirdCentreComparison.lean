module

public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.ExplicitChangeField
public import CoreLean.WilsonLoop.Core.ExplicitConditionsBridge
public import CoreLean.WilsonLoop.Core.LogMoveField
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryComplexified

/-!
# The outer field at the real centre

Core `prop:chain-excess` and `prop:third-pair`. At zero the three factors of
the outer representative are real. We take their product in the unit of
the common sequence and extend the real gauge by the identity.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e R e' R' e'' R'' : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} {he'' : e'' ≤ S.mT}
  {D : DomainSeq S e he R} {X : Finset (Site S.size)}

/-- The comparison at zero of the family of `exists_family_thirdExcess`
(Core `prop:third-pair`). The three bounds are those of the excess, the
argument and the representative of the base respectively. -/
theorem thirdCentreComparison [NeZero R'] {𝔖 : LocalisedSetting (S := S) he'' R'' he' R'}
    {hG : G.LieInput} {βd τ : ℝ} {U : Config N S.size}
    {W c : ℂ → Config N S.size} {B A Δ : ℂ → Form1 N S.size}
    {w : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {ρ q : Site S.size → ℝ}
    (hU : IsGField G U) (hX : X ⊆ 𝔖.Y) (hD : ∀ x ∈ X, D.toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc x)
    (ht : τ ≤ 1 / 4096) (hq : ∀ x ∈ X, q x ≤ 1 / 8192) (hρ : ∀ x ∈ X, ρ x ≤ 1 / 1024)
    (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, IsBaseRep 𝔖 hG βd τ U (B (y * Complex.I)) (W (y * Complex.I)))
    (ha : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ X, unitNorm U (A (y * Complex.I)) (D.spacingAt x) x ≤ q x)
    (hexc : ∀ y ∈ Set.Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I
      (∀ x ∈ X, unitNorm U (Δ z) (D.spacingAt x) x ≤ ρ x) ∧
      EqOnBondsIn X (c z) ((expMul (S.spacing 0 : ℂ) (Δ z)
        (expMul (S.spacing 0 : ℂ) (A z) (W z))).gauge (w z)))
    (hr : ∀ᶠ t : ℝ in 𝓝 0, (∀ b ∈ bondsIn X, W t b.1 b.2 ∈ G.carrier ∧ A t b.1 b.2 ∈ G.lie) ∧
      (∀ b ∈ bondsIn X, Δ t b.1 b.2 ∈ G.lie) ∧ ∀ x ∈ X, w t x ∈ G.carrier) :
    ∃ (g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (H : Form1 N S.size),
      (∀ x, g x ∈ G.carrier) ∧ (∀ x ∈ X, g x = w 0 x) ∧
      (∀ b ∈ bondsIn X, H b.1 b.2 ∈ G.lie) ∧
      EqOnBondsIn X ((c 0).gauge g⁻¹) (expMul (S.spacing 0 : ℂ) H U) ∧
      ∀ x ∈ X, unitNorm U H (D.spacingAt x) x ≤ 2 * (ρ x + 2 * (q x + τ)) := by
  classical
  have hzero : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have b₀ := hb 0 hzero
  have a₀ := ha 0 hzero
  have e₀ := hexc 0 hzero
  have r₀ := hr.self_of_nhds
  simp only [Complex.ofReal_zero, zero_mul] at b₀ a₀ e₀ r₀
  let g := fun x ↦ if x ∈ X then w 0 x else 1
  let T := movedForm (S.spacing 0) (A 0) (B 0)
  let H := movedForm (S.spacing 0) (Δ 0) T
  have hg (x) (hx : x ∈ X) : g x = w 0 x := ite_eq_left hx
  have hXX := hX.trans 𝔖.Y_subset_X
  have hp := S.spacing_pos 0
  have hl (x) : S.spacing 0 ≤ D.spacingAt x := S.spacing_monotone (Nat.zero_le _)
  have hB (x) (hx : x ∈ X) : unitNorm U (B 0) (D.spacingAt x) x ≤ τ :=
    (unitNorm_mono_unit (D.spacingAt_pos x).le (S.spacing_monotone (hD x hx))).trans
      (b₀.unitNorm_le x (hX hx))
  have hT (x) (hx : x ∈ X) : unitNorm U T (D.spacingAt x) x ≤ 2 * (q x + τ) :=
    (unitNorm_movedForm_le hU (hl x) ((a₀ x hx).trans ((hq x hx).trans (by norm_num)))
      ((hB x hx).trans (ht.trans (by norm_num)))).trans
        (mul_le_mul_of_nonneg_left (add_le_add (a₀ x hx) (hB x hx)) (by norm_num))
  have hs (x) (hx : x ∈ X) : 2 * (q x + τ) ≤ 1 / 512 := by linarith only [hq x hx, ht]
  have hH (x) (hx : x ∈ X) : unitNorm U H (D.spacingAt x) x ≤ 2 * (ρ x + 2 * (q x + τ)) :=
    (unitNorm_movedForm_le hU (hl x) ((e₀.1 x hx).trans ((hρ x hx).trans (by norm_num)))
      ((hT x hx).trans (hs x hx))).trans
        (mul_le_mul_of_nonneg_left (add_le_add (e₀.1 x hx) (hT x hx)) (by norm_num))
  have bond (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn X) :
      H b.1 b.2 ∈ G.lie ∧ (c 0).gauge g⁻¹ b.1 b.2 = expMul (S.spacing 0 : ℂ) H U b.1 b.2 := by
    obtain ⟨hx, hy⟩ := mem_bondsIn.1 hb
    have size {P : Form1 N S.size} {u : ℝ} (hu : unitNorm U P (D.spacingAt b.2) b.2 ≤ u)
        (hu' : u ≤ 1 / 512) : S.spacing 0 * ‖P b.1 b.2‖ ≤ 1 / 512 :=
      (mul_le_mul_of_nonneg_right (hl b.2) (norm_nonneg _)).trans
        ((mul_norm_le_unitNorm (D.spacingAt_pos b.2).le b.1).trans (hu.trans hu'))
    have sB := size (hB _ hx) (ht.trans (by norm_num))
    have sA := size (a₀ _ hx) ((hq _ hx).trans (by norm_num))
    have sT := size (hT _ hx) (hs _ hx)
    have sΔ := size (e₀.1 _ hx) ((hρ _ hx).trans (by norm_num))
    have hbx := bondsIn_mono hXX hb
    have ew := b₀.eq b hbx
    have rb : B 0 b.1 b.2 ∈ G.lie := by
      have hu := G.carrier.mul_mem (r₀.1 b hb).1 (G.carrier.inv_mem (hU b.1 b.2))
      rw [ew, expMul, mul_inv_cancel_right, mul_smul] at hu
      have hn : ‖(S.spacing 0 : ℂ) • B 0 b.1 b.2‖ < Real.log 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hp.le]
        linarith only [sB, Real.log_two_gt_d9]
      have h := GaugeGroup.mem_lie_of_expU_mem_unitaryGroup
        ((G.lieCSubmodule hG).smul_mem _ (b₀.form_mem b hbx)) hn (G.unitary _ hu)
      simpa only [← Complex.ofReal_inv, smul_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hp.ne', Complex.ofReal_one, one_smul] using G.smul_mem_lie h (S.spacing 0)⁻¹
    have rt : T b.1 b.2 ∈ G.lie := movedForm_mem_lie hG hp (r₀.1 b hb).2 rb
      (by linarith only [sA, sB])
    refine ⟨movedForm_mem_lie hG hp (r₀.2.1 b hb) rt (by linarith only [sΔ, sT]), ?_⟩
    have eT := expU_movedForm (S := S) (A := A 0) (A' := B 0) (μ := b.1) (x := b.2)
      (by linarith only [sA]) (by linarith only [sB])
    have eH := expU_movedForm (S := S) (A := Δ 0) (A' := T) (μ := b.1) (x := b.2)
      (by linarith only [sΔ]) (by linarith only [sT])
    rw [Config.gauge, e₀.2 b hb, Config.gauge, Pi.inv_apply, Pi.inv_apply, hg _ hx, hg _ hy]
    simp only [H, expMul, ew, eH, T, eT]
    group
  refine ⟨g, H, fun x ↦ ?_, hg, fun b hb ↦ (bond b hb).1, fun b hb ↦ (bond b hb).2, hH⟩
  by_cases hx : x ∈ X
  · rw [hg x hx]
    exact r₀.2.2 x hx
  · simp only [g, ite_eq_right hx, one_mem]

open Lattices SeqDom SequenceAverages RetainedSmallField PairConcrete SequenceOperators

/-- The bound of the product from `thirdCentreComparison` gives the field
change in Core `prop:membership-chain`(a), (b). Only the linear change of
unit is needed at neighbouring sites, even across a layer boundary. -/
theorem thirdCentreFieldSize {C : CubeSystem} {he₀ : C.eM ≤ C.mT} [NeZero R']
    (D₀ : DomainSeq C.toScales C.eM he₀ R') {he : e ≤ C.mT}
    {D : DomainSeq C.toScales e he R} {X : Finset (Site C.size)}
    {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {j : ℕ}
    {U : Config N C.size} {H : Form1 N C.size} {p : Site C.size → ℝ} {m : ℕ → ℝ}
    (hH : ∀ x ∈ X, unitNorm U H (D.spacingAt x) x ≤ p x)
    (hs : ∀ i ≤ j, m i ∈ Set.Icc 0 (1 / 1024))
    (hl : ∀ x ∈ X, ∀ i, InLayer D₀.toSeqDom Ω j i (x.cast D₀.size_eq_N0) →
      i ≤ D.toDomSeq.sc x ∧ ∀ y ∈ X,
        dist (D₀.toSeqDom.ef (x.cast D₀.size_eq_N0)) (D₀.toSeqDom.ef (y.cast D₀.size_eq_N0)) ≤
          C.spacing i → C.spacing i / D.spacingAt y * p y ≤ m i) :
    FieldChangeSize D₀.toSeqDom Ω j (C.toTorus X) (U.cast D₀.size_eq_N0)
      (Form1.cast D₀.size_eq_N0 H) (fun i _ ↦ m i) := by
  have hX := D₀.ef_preimage_toTorus X
  refine ⟨fun i _ hi _ ↦ hs i hi.le, ?_, ?_⟩
  · intro i x hi hx μ y hy hd
    obtain ⟨x, rfl⟩ := Site.cast_surjective D₀.size_eq_N0 x
    obtain ⟨y, rfl⟩ := Site.cast_surjective D₀.size_eq_N0 y
    have hx' := D₀.ef_cast_mem_toTorus_iff.1 hx
    have hy' := (mem_bondsIn.1 ((cast_mem_bondsOf_fineSet_iff hX).1 hy)).1
    rw [D₀.sp_toSeqDom] at hd ⊢
    rw [Form1.cast_apply_cast]
    have ha := D.spacingAt_pos y
    have h := (mul_norm_le_unitNorm ha.le μ).trans (hH y hy')
    refine le_trans ?_ ((hl x hx' i hi).2 y hy' hd)
    apply le_trans _ (mul_le_mul_of_nonneg_left h (div_nonneg (C.spacing_pos i).le ha.le))
    rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']
  · intro i x hi μ ν hp
    obtain ⟨x, rfl⟩ := Site.cast_surjective D₀.size_eq_N0 x
    have hx := (plaqCorners_subset_iff.1 ((plaqIn_fineSet_cast_iff hX).1 hp)).1
    obtain ⟨hle, hnear⟩ := hl x hx i hi
    rw [D₀.sp_toSeqDom, D₀.aC_toSeqDom, gradU, Dfw_cast]
    have ha := D.spacingAt_pos x
    have hb := C.spacing_pos i
    have h := (sq_mul_norm_gradU_le_unitNorm ha.le (μ,ν)).trans (hH x hx)
    refine le_trans ?_ (hnear x hx (by rw [dist_self]; exact hb.le))
    apply le_trans _ (mul_le_mul_of_nonneg_left h (div_nonneg hb.le ha.le))
    rw [sq, sq, ← mul_assoc, div_mul_eq_mul_div]
    have heq : C.spacing i * (D.spacingAt x * D.spacingAt x) / D.spacingAt x =
        C.spacing i * D.spacingAt x := by
      rw [← mul_assoc, mul_div_cancel_right₀ _ ha.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (C.spacing_monotone hle) hb.le) (norm_nonneg _)

end CoreLean.WilsonLoop
