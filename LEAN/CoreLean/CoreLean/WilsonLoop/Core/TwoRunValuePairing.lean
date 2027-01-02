module

public import CoreLean.WilsonLoop.Core.TensorDivergenceNear
public import CoreLean.WilsonLoop.Core.TwoRunCurlPairing
import CoreLean.NC5a
import CoreLean.SFShellDecay
import CoreLean.VertexWeakPsi
import CoreLean.WalkUnits
import CoreLean.WalkVFacG2
import CoreLean.WilsonLoop.Core.ChangeOfBase
import CoreLean.WilsonLoop.Core.GradientAverage
import CoreLean.WilsonLoop.Core.RegularAverageField
import CoreLean.WilsonLoop.Core.ScalarDefect
import CoreLean.WilsonLoop.Core.StraightLiftLocalBounds
import CoreLean.WilsonLoop.Core.StraightLiftLocality
import CoreLean.WilsonLoop.Core.TwoLatticeProducts
import CoreLean.WilsonLoop.Core.TwoRunCubeLipschitz
import CoreLean.WilsonLoop.Core.TwoRunFlatGauge
import CoreLean.WilsonLoop.Core.TwoRunQuadraticPairing
import CoreLean.WilsonLoop.Core.TwoRunShiftedArgument
import CoreLean.WilsonLoop.Core.WeightedNormSums

/-!
# Pairing the values of a test field on two lattices

## Main statement

`TwoRunStep.exists_pair_value_sub_le` estimates the value terms in the comparison of
`μ₁` and `μ₂` in Supplement `prop:two-run-gradients`.

## Implementation notes

Transpose the lift to obtain a fine pairing with `(1 - 𝓛Q₁)w` and a coarse pairing
with the tensor divergence. The lift at the identity preserves constants. On the
coarse lattice, localise the test field by the cell partition and sum by parts
in the gauge of each cell. Both terms retain the full factor `a₀/a_n`.

## References

Supplement `prop:two-run-gradients`, `eq:neighbouring-fields`, `lem:form-lift`,
`eq:tensor-form`, `lem:tensor-divergence`(ii) and Core `lem:covariance`.
-/

public section

open scoped Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkLocal
  PairConcrete ConcretePairing LatticePaths BlockHolonomies RelativeAverage RegularAverages
  Blocks SmallFieldBlocks Transports RetainedUnit LatticeKappa CubeGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- Compare with a constant at the identity using the mass of the stencil
(Supplement `lem:two-lattice-products`, `lem:form-lift`). -/
private theorem norm_straightLift_sub_const {h m k j : ℕ} (hj : j < k)
    (hn : 4 * h + 4 ≤ nn h m k j) {V : Config N (nn h m k j)}
    {K a b M : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hL : NearPair (straightLift V hj ⊤) (straightLift 1 hj ⊤) K a)
    (z : Site (nn h m k j)) (A : Form1 N (nn h m k (j + 1))) (Z : Fin 4 → Mat)
    (hZ : ∀ i, ‖Z i‖ ≤ M)
    (hX : ∀ i y, dinf z (up h m k j y) ≤ 9 * h + 3 → ‖A i y - Z i‖ ≤ b)
    (i : Fin 4) : ‖straightLift V hj ⊤ A i z - Z i‖ ≤ K * (b + a * M) := by
  let F : Form1 N (nn h m k (j + 1)) := fun l _ ↦ Z l
  let D : Form1 N (nn h m k (j + 1)) :=
    fun l y ↦ if dinf z (up h m k j y) ≤ 9 * h + 3 then A l y - Z l else 0
  have hD : ‖D‖ ≤ b := Form1.norm_le_of_forall hb fun l y ↦ by
    by_cases hy : dinf z (up h m k j y) ≤ 9 * h + 3
    · simpa only [D, ite_eq_left hy] using hX l y hy
    simp [D, hy, hb]
  have hd : straightLift V hj ⊤ A i z = straightLift V hj ⊤ D i z +
      straightLift V hj ⊤ F i z := by
    rw [← Pi.add_apply, ← Pi.add_apply, ← map_add]
    refine straightLift_apply_congr_of_dinf V hj ⊤ hn i z fun l y hy ↦ ?_
    simp [D, F, show dinf z (up h m k j y) ≤ 9 * h + 3 by omega]
  have hf : straightLift 1 hj ⊤ F i z = Z i := by
    rw [straightLift_one_apply hj hn, show F i = fun _ ↦ Z i from rfl, ← sum_smul,
      (isUnitStencil_straightLiftWeight h m hj).mass, one_smul]
  rw [hd, add_sub_assoc, ← hf, mul_add, ← mul_assoc]
  have hF : ‖F‖ ≤ M := Form1.norm_le_of_forall ((norm_nonneg _).trans (hZ 0)) (fun l _ ↦ hZ l)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Form1.norm_apply_le (straightLift V hj ⊤ D) i z).trans
      ((hL.left_le D).trans (mul_le_mul_of_nonneg_left hD hK))
  · exact (Form1.norm_apply_le (straightLift V hj ⊤ F - straightLift 1 hj ⊤ F) i z).trans
      ((hL.sub_le F).trans (mul_le_mul_of_nonneg_left hF (mul_nonneg hK ha)))

/-- The lift of coarse values within `b` of a constant in a local gauge
(Supplement `lem:form-lift`, `prop:two-run-gradients`). -/
private theorem exists_norm_Ad_straightLift_sub_le (N h : ℕ) [NeZero N] :
    ∃ c > 0, ∃ K, 0 ≤ K ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ (W : Config N (nn h m k j)) (u : Site (nn h m k j) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (z : Site (nn h m k j)) {a b M : ℝ}, 0 ≤ a → a ≤ c → 0 ≤ b →
        (∀ x, IsU (u x)) →
        (∀ e ∈ bondsIn (siteBox z (9 * h + 3 + (9 * h + 3))),
          IsU (W.gauge u e.1 e.2) ∧ ‖(W.gauge u e.1 e.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) →
        ∀ (X : Form1 N (nn h m k (j + 1))) (Z : Fin 4 → Matrix (Fin N) (Fin N) ℂ),
          (∀ i, ‖Z i‖ ≤ M) →
          (∀ i y, dinf z (up h m k j y) ≤ 9 * h + 3 →
            ‖Ad (u (up h m k j y)) (X i y) - Z i‖ ≤ b) →
          ∀ i, ‖Ad (u z) (straightLift W hj ⊤ X i z) - Z i‖ ≤ K * (b + a * M) := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_nearPair_straightLift N h
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  refine ⟨min c (4096 * Real.sqrt N * (2 * h + 1) ^ 2 * 4)⁻¹, by positivity, K, hK, ?_⟩
  intro m k j hj hn W u z a b M ha hac hb hu hW X Z hZ hX i
  let R := 9 * h + 3
  let B := siteBox z (R + R)
  let V := (W.gauge u).restrictOn B
  let v := fun x ↦ (u x)⁻¹
  have hpair : IsNearOnePair V V a 0 :=
    .restrictOn ha le_rfl fun e he ↦
      ⟨(hW e he).1, (hW e he).1, (hW e he).2, (hW e he).2, by simp⟩
  have hp (S : Set (Site (nn h m k j))) : PlaqBoundHS V S (4 * a) := by
    refine ChangeOfBase.plaqBoundHS_of_norm_gauge_sub_one_le (u := fun _ ↦ 1)
      (fun _ ↦ IsU.one) fun l x _ _ ↦ ?_
    simpa [Config.gauge] using And.intro (show IsU (V l x) from hpair.gauge l x) (hpair.near l x)
  have hsmall : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * (4 * a) ≤ 1 := by
    rw [← mul_assoc, ← le_inv_mul_iff₀ (by positivity), mul_one]
    exact hac.trans (min_le_right _ _)
  have he : EqOnBondsIn B (V.gauge v) W := by
    intro e he
    conv_rhs => rw [← RelativeAverage.gauge_gauge_inv W u]
    exact congrArg (fun g ↦ v e.2 * g * (v (e.2 + unit _ e.1))⁻¹)
      ((W.gauge u).eqOnBondsIn_restrictOn B e he)
  let Y : Form1 N (nn h m k (j + 1)) :=
    fun l y ↦ if dinf z (up h m k j y) ≤ R then X l y else 0
  have hloc : straightLift W hj ⊤ X i z = straightLift (V.gauge v) hj ⊤ Y i z := by
    rw [straightLift_congr_config hj hn (c := z) (r := R) (X := Y) (fun l y hy ↦ by
      rw [dinf_comm]; exact of_not_not fun h ↦ hy (ite_eq_right h)) he]
    refine straightLift_apply_congr_of_dinf W hj ⊤ hn i z fun l y hy ↦ ?_
    exact (ite_eq_left (by unfold R; omega)).symm
  let A := AdF1 (u ∘ up h m k j) Y
  have hcov := straightLift_gauge V hj ⊤ v hn (fun x ↦ (hu x).inv) (fun _ _ _ ↦
    ⟨goodAt_of_plaqBoundHS hpair.gauge (hp _) hsmall,
      goodAt_of_plaqBoundHS hpair.gauge (hp _) hsmall,
      loopsGood_of_plaqBoundHS hpair.gauge (hp _) (by linarith)⟩) A
  rw [show AdF1 (v ∘ up h m k j) A = Y from funext fun _ ↦ funext fun _ ↦ Ad_inv_Ad _ _]
    at hcov
  rw [hloc, hcov, AdF1, ← Ad_mul, show u z * v z = 1 from mul_inv_cancel _, Ad_one]
  have hL := (H (D := ⊤) hj hn (.of_one hpair.gauge hpair.near) (hac.trans (min_le_left _ _))).2
  refine norm_straightLift_sub_const hj hn hK ha hb hL z A Z hZ (fun l y hy ↦ ?_) i
  simpa only [A, AdF1, Y, ite_eq_left (show dinf z (up h m k j y) ≤ R from hy),
    Function.comp_apply] using hX l y hy

variable (T : TwoRunStep hG ν) (y₀ : Bp T.shift.fine)
  (w : Form1 N (SequenceAverages.N0 T.shift.fine))

local notation "Fine" => SequenceAverages.N0 T.shift.fine
local notation "A₀" => SequenceAverages.N0 T.A
local notation "toA" => nn_succ_succ (hS T.A) T.A.mT T.A.k 0
local notation "Qw" => T.shift.fieldMap T.quadB.U w
local notation "lift[" A "," U "]" =>
  firstFormLift (h := hS A) (m := SeqDom.mT A) (k := SeqDom.k A) U
local notation "ratio" => (a0 T.A / T.spacing)
local notation "E" => Real.exp (ν.θ * (96 * ν.L + 8))

/-- The weighted bounds on the neighbourhood read by the lift and the first average
(Supplement `eq:neighbouring-fields`). -/
private theorem bounds_near (z x : Site Fine)
    (hx : dist (T.shift.fine.ef x) (T.shift.fine.ef z) ≤ 20 * a0 T.A) (i l : Fin 4) :
    T.spacing * ‖w i x‖ + T.spacing ^ 2 * ‖Dfw (aC T.shift.fine) T.quadB.U l (w i) x‖ ≤
      2 * E * T.weightedNormB y₀ w * T.decayB y₀ z := by
  let S := T.shift.fine
  have hd : dinf x z ≤ 20 * T.A.L := by
    rw [WalkFamilies.dist_ef_eq, T.shift.a0_eq_mul_a0_fine, ← mul_assoc,
      mul_le_mul_iff_left₀ (a0_pos _)] at hx
    exact_mod_cast hx
  have hd₁ : S.dF x z ≤ 80 * ν.L := by
    refine (S.dF_le_d1 x z).trans ?_
    rw [← T.L_eq]
    exact_mod_cast (S.d1_le_four_dinf x z).trans (by omega)
  have he : Real.exp (ν.θ * (16 * ν.L + 4)) * T.decayB y₀ x ≤ E * T.decayB y₀ z := by
    rw [decayB_eq, decayB_eq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hb : S.dF (bc S.toDomSeq x) x ≤ 2 := by rw [S.dF_comm]; exact SFBounds.dF_bc_le S x
    have h : S.dF y₀.val (bc S.toDomSeq z) ≤ S.dF y₀.val (bc S.toDomSeq x) + (80 * ν.L + 4) := by
      linarith only [hd₁, hb, SFBounds.dF_bc_le S z, S.dF_triangle y₀.val (bc S.toDomSeq x) x,
        S.dF_triangle y₀.val x z, S.dF_triangle y₀.val z (bc S.toDomSeq z)]
    linarith only [mul_le_mul_of_nonneg_left h ν.θ_pos.le]
  obtain ⟨hw, hD, -⟩ := T.bounds_le_weightedNormB y₀ w x x
    ((dinf_self _).trans_le (Nat.zero_le _)) le_rfl
  refine (add_le_add (hw i) (hD l i)).trans ?_
  rw [← two_mul]
  linarith only [mul_le_mul_of_nonneg_right he (T.weightedNormB_nonneg y₀ w)]

/-- The first average reads only bonds starting within `2a₀`. -/
private theorem near_of_fieldMap_ne_zero {Z : Set (Tor (ellT T.A.L T.A.mT))}
    (hw : w ∈ retainedTripleFineSpace (S := T.shift.fine) hG Z)
    {i x} (hx : Qw i x ≠ 0) : ∃ p ∈ Z, dist (T.A.ef x) p ≤ 2 * a0 T.A := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective toA x
  by_contra h
  apply hx
  refine (T.shift.firstQ_apply_cast T.quadB.U w i y).trans
    (Qstep_apply_eq_zero T.A.k.succ_pos _ fun j z hz ↦ ?_)
  exact ((mem_retainedTripleFineSpace_iff _).1 hw).2 j z fun hm ↦
    h ⟨_, hm.1, T.shift.dist_le_of_boxBond hz⟩

/-- Pointwise bounds on both lattices, in the units of the common layer
(Supplement `prop:two-run-gradients`, `eq:neighbouring-fields`). -/
private theorem exists_value_bounds (hG : G.LieInput) (ν : TwoRunNumbers)
    (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ (y₀ : Bp T.shift.fine), ∀ w ∈ retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ),
      (∀ i z, w i z - lift[T.A,T.quadB.U] (T.shift.fieldMap T.quadB.U w) i z ≠ 0 →
        (∃ p ∈ T.zB Yc σ, dist (T.shift.fine.ef z) p ≤ 8 * a0 T.A) ∧
        ‖w i z - lift[T.A,T.quadB.U] (T.shift.fieldMap T.quadB.U w) i z‖ ≤
          (a0 T.A / T.spacing) * (C * T.weightedNormB y₀ w / T.spacing * T.decayB y₀ z)) ∧
      ∀ i l x, ‖(T.shift.fieldMap T.quadB.U w) i x‖ ≤
        C * T.weightedNormB y₀ w / T.spacing * T.decayB y₀ (T.fineBase x) ∧
        ‖(T.shift.fieldMap T.quadB.U w) i (x + unit _ l)‖ ≤
          C * T.weightedNormB y₀ w / T.spacing * T.decayB y₀ (T.fineBase x) ∧
        ‖Dfw 1 T.quadA.U l ((T.shift.fieldMap T.quadB.U w) i) x‖ ≤ (a0 T.A / T.spacing) *
          (C * T.weightedNormB y₀ w / T.spacing * T.decayB y₀ (T.fineBase x)) := by
  obtain ⟨c₀, hc₀, B, hB, H⟩ := exists_isFlatGauge hG ν hGc
  obtain ⟨c₁, hc₁, C, hC, HQ⟩ := exists_fieldMap_sub_le_of_isFlatGauge hG ν
  obtain ⟨c₂, hc₂, D, hD, HD⟩ := exists_norm_Dfw_fieldMap_le_of_isFlatGauge hG ν
  obtain ⟨c₃, hc₃, K, hK, HL⟩ := exists_norm_Ad_straightLift_sub_le N ((ν.L - 1) / 2)
  let J := K * (C + 1) + (C + 1) + D
  have hJ : 0 ≤ J := by unfold J; positivity
  let F := 2 * Real.exp (ν.θ * (96 * ν.L + 8))
  have hF : 0 ≤ F := by unfold F; positivity
  refine ⟨min c₀ (min (min c₁ c₂) (min c₃ 1) / (B + 1)), by positivity, J * F, by positivity, ?_⟩
  intro T hT Yc σ s hs y₀ w hw
  have ht := T.spacing_pos
  have ha := a0_pos T.A
  have hb := a0_pos T.shift.fine
  have hα := T.α_nonneg
  have hδ := (le_div_iff₀' (by positivity : 0 < B + 1)).mp (hT.trans (min_le_right _ _))
  have hδ' := (show B * T.α ≤ (B + 1) * T.α by linarith).trans hδ
  simp only [le_min_iff] at hδ'
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hδ'
  let r := a0 T.A / T.spacing
  let P := fun z ↦ F * T.weightedNormB y₀ w * T.decayB y₀ z
  let X := T.shift.fieldMap T.quadB.U w
  have hP z : 0 ≤ P z :=
    mul_nonneg (mul_nonneg hF (T.weightedNormB_nonneg y₀ w)) (T.decayB_pos _ _).le
  have hscale : 28 * a0 T.A ≤ T.spacing := by
    have hn : 28 ≤ T.A.L ^ T.n :=
      T.setting.L_ge.trans (Nat.le_self_pow (by have := T.one_le_n; omega) _)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) ha.le
  have hr : 0 ≤ r := div_nonneg ha.le ht.le
  have hr' : r ≤ 1 := (div_le_one ht).2 T.a0_le_spacing
  have hw₀ i z : ‖w i z‖ ≤ P z / T.spacing := by
    apply (le_div_iff₀' ht).mpr
    exact (le_add_of_nonneg_right (by positivity)).trans
      (T.bounds_near y₀ w z z (by rw [dist_self]; positivity) i i)
  have hbound (z o) {u} (hu : T.IsFlatGauge o (3 * T.spacing) (B * T.α) u)
      (hz : dist (T.shift.fine.ef z) (T.A.ef o) ≤ 5 * a0 T.A) i x
      (hx : dist (T.shift.fine.ef z) (T.A.ef x) ≤ 5 * a0 T.A) :
      ‖Ad (u (T.fineBase x)) (X i x) - Ad (u z) (w i z)‖ ≤ C * P z * r / T.spacing := by
    refine (le_div_iff₀' ht).2 (HQ T o hu h₁ w x ?_ (fun κ l y hy ↦ ?_) i z (by linarith))
    · linarith only [ha, hscale, hz, hx, dist_triangle_left (T.A.ef x) (T.A.ef o)
        (T.shift.fine.ef z)]
    exact T.bounds_near y₀ w z y ((dist_triangle _ (T.A.ef x) _).trans
      (by rw [dist_comm (T.A.ef x)]; linarith)) κ l
  have hJ₁ : K * (C + 1) ≤ J := by unfold J; linarith
  have hJ₂ : C + 1 ≤ J := by unfold J; nlinarith
  have hJ₃ : D ≤ J := by unfold J; nlinarith
  have he z : J * F * T.weightedNormB y₀ w / T.spacing * T.decayB y₀ z =
      J * P z / T.spacing := by unfold P; ring
  have hnear {i x} := T.near_of_fieldMap_ne_zero w hw (i := i) (x := x)
  constructor
  · -- Fine error. A nonzero summand fixes a box where we can use the flat gauge.
    intro i z hz
    let e := nn_succ_succ (hS T.A) T.A.mT T.A.k 0
    let Y := Qstep (hS T.A) T.A.mT (T.A.k + 1) 0 T.quadB.U w
    have hY l y : X l (Site.cast e y) = Y l y := T.shift.firstQ_apply_cast T.quadB.U w l y
    let L := straightLift (h := hS T.A) (m := T.A.mT) (k := T.A.k + 1) T.quadB.U
      T.A.k.succ_pos ⊤
    have hL : lift[T.A,T.quadB.U] X = L Y := by
      change L ((Form1.castₗ e).symm (Form1.castₗ e Y)) = L Y
      rw [LinearEquiv.symm_apply_apply]
    rw [hL] at hz
    have hrad y (hy : dinf z (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ 9 * hS T.A + 3) :
        dist (T.shift.fine.ef z) (T.A.ef (Site.cast e y)) ≤ 5 * a0 T.A := by
      rw [T.dist_fine_ef_ef, T.fineBase_cast, T.shift.a0_eq_mul_a0_fine, ← mul_assoc,
        mul_le_mul_iff_left₀ hb]
      have := L_eq T.A
      exact_mod_cast (by omega : dinf z (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ 5 * T.A.L)
    have hZ : ∃ p ∈ T.zB Yc σ, dist (T.shift.fine.ef z) p ≤ 8 * a0 T.A := by
      by_contra hn
      have hwz := ((mem_retainedTripleFineSpace_iff _).1 hw).2 i z fun h ↦
        hn ⟨_, h.1, by rw [dist_self]; positivity⟩
      apply hz
      rw [hwz, zero_sub, neg_eq_zero]
      refine straightLift_apply_eq_zero (h := hS T.A) (m := T.A.mT) (k := T.A.k + 1)
        T.quadB.U T.A.k.succ_pos
        (X := Y) (s := z) (μ := i) fun l y hy ↦ ?_
      by_contra h
      obtain ⟨p, hp, hd⟩ := hnear (show X l (Site.cast e y) ≠ 0 by rwa [hY])
      exact hn ⟨p, hp, (dist_triangle _ _ _).trans
        ((add_le_add (hrad y hy) hd).trans (by linarith))⟩
    refine ⟨hZ, ?_⟩
    obtain ⟨p, hp, hd⟩ := hZ
    let o := Site.cast e (blockIndex T.A.k.succ_pos z)
    have ho : dist (T.shift.fine.ef z) (T.A.ef o) ≤ 5 * a0 T.A :=
      hrad _ ((dinf_up_blockIndex_le (h := hS T.A) (m := T.A.mT) T.A.k.succ_pos z).trans
        (by omega))
    obtain ⟨u, hu⟩ := H T (hT.trans (min_le_left _ _)) Yc σ s hs o
      ⟨p, hp, by linarith [dist_triangle_left (T.A.ef o) p (T.shift.fine.ef z)]⟩
    have ha' : B * T.α * (a0 T.shift.fine / T.spacing) ≤ r :=
      (mul_le_of_le_one_left (by positivity) h₄).trans
        (div_le_div_of_nonneg_right T.shift.a0_fine_le_a0 ht.le)
    have hc : B * T.α * (a0 T.shift.fine / T.spacing) ≤ c₃ :=
      (mul_le_of_le_one_right (by positivity) ((div_le_one ht).2 T.a0_fine_le_spacing)).trans h₃
    rw [← show hS T.A = (ν.L - 1) / 2 by rw [hS, T.L_eq]] at HL
    have hh : 1 ≤ hS T.A := by have := L_eq T.A; have := T.twelve_le_L; omega
    have hpz := hP z
    have h := HL (m := T.A.mT) (k := T.A.k + 1) T.A.k.succ_pos
      (four_mul_add_four_le_nn hh T.A.one_le_mT T.A.k.succ_pos)
      T.quadB.U u z (b := C * P z * r / T.spacing) (by positivity) hc (by positivity)
      (fun x ↦ G.unitary _ (hu.mem x)) (fun b hb' ↦ ?_) Y (fun l ↦ Ad (u z) (w l z))
      (M := P z / T.spacing) (fun l ↦ by rw [G.opNorm_Ad (hu.mem _)]; exact hw₀ _ _)
      (fun l y hy ↦ ?_) i
    · rw [hL, norm_sub_rev, ← G.opNorm_Ad (hu.mem z), Ad_sub, he]
      refine le_trans h ?_
      refine ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right ha' (div_nonneg hpz ht.le))) hK).trans ?_)
      calc _ = r * (K * (C + 1) * P z / T.spacing) := by ring
           _ ≤ _ := by change _ ≤ r * _; gcongr
    · refine ⟨G.unitary _ (G.carrier.mul_mem (G.carrier.mul_mem (hu.mem _) (T.gauge _ _))
        (G.carrier.inv_mem (hu.mem _))), hu.fine _ _ ?_⟩
      have hd' := mem_siteBox.1 (mem_bondsIn.1 hb').1
      have hdist : dist (T.shift.fine.ef b.2) (T.shift.fine.ef z) ≤ 9 * a0 T.A := by
        refine (WalkFamilies.dist_ef_eq (S := T.shift.fine) b.2 z).trans_le ?_
        rw [T.shift.a0_eq_mul_a0_fine, ← mul_assoc, mul_le_mul_iff_left₀ hb]
        have := L_eq T.A
        exact_mod_cast (by omega : dinf b.2 z ≤ 9 * T.A.L)
      exact (dist_triangle _ _ _).trans ((add_le_add hdist ho).trans (by linarith))
    · have h := hbound z o hu ho l _ (hrad y hy)
      rwa [T.fineBase_cast, hY] at h
  · -- Coarse test field. Use the same weight at both ends of the bond.
    intro i l x
    let z := T.fineBase x
    have hpz := hP z
    have hzx : dist (T.shift.fine.ef z) (T.A.ef x) ≤ 5 * a0 T.A := by
      rw [T.ef_fineBase, dist_self]; positivity
    have hd := WalkFamilies.dist_ef_add_unit (S := T.A) x l
    rw [he]
    by_cases hx : ∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 4 * T.spacing
    · obtain ⟨u, hu⟩ := H T (hT.trans (min_le_left _ _)) Yc σ s hs x hx
      have hval y (hy : dist (T.A.ef y) (T.A.ef x) ≤ a0 T.A) :
          ‖X i y‖ ≤ J * P z / T.spacing := by
        rw [← G.opNorm_Ad (hu.mem (T.fineBase y))]
        refine (norm_le_norm_sub_add _ (Ad (u z) (w i z))).trans ?_
        have h := hbound z x hu hzx i y (by rw [T.ef_fineBase, dist_comm]; linarith)
        rw [G.opNorm_Ad (hu.mem _)]
        refine (add_le_add h (hw₀ i z)).trans ?_
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ ht.le
        nlinarith only [mul_le_mul_of_nonneg_left hr' (mul_nonneg hC hpz),
          mul_le_mul_of_nonneg_right hJ₂ hpz]
      refine ⟨hval x (by rw [dist_self]; positivity), hval _ hd, ?_⟩
      have h := HD T x hu h₂ w (r := P z) x (by rw [dist_self]; linarith)
        (fun κ j y hy ↦ T.bounds_near y₀ w z y (by rw [T.ef_fineBase]; linarith) κ j) i l
      rw [Dfw_one_eq (aC_ne T.A), norm_smul, aC, Complex.norm_real, Real.norm_of_nonneg ha.le]
      refine ((le_div_iff₀' ht).2 h).trans ?_
      rw [← mul_div_assoc (a0 T.A / T.spacing)]
      apply div_le_div_of_nonneg_right _ ht.le
      change _ ≤ r * _
      linarith only [mul_le_mul_of_nonneg_right hJ₃ (mul_nonneg hpz hr)]
    have hzero y (hy : dist (T.A.ef y) (T.A.ef x) ≤ a0 T.A) : X i y = 0 := by
      by_contra h
      obtain ⟨p, hp, hp'⟩ := hnear h
      exact hx ⟨p, hp, by linarith [dist_triangle_left (T.A.ef x) p (T.A.ef y)]⟩
    simp only [X] at hzero
    simp only [Dfw, hzero x (by rw [dist_self]; positivity), hzero _ hd,
      BlockAverageTransports.Ad_zero, sub_self, smul_zero, norm_zero]
    exact ⟨by positivity, by positivity, mul_nonneg hr (by positivity)⟩

omit [NeZero N] in
/-- The size of a localised difference in the gauge of one cell
(Supplement `lem:tensor-divergence`(ii)). -/
private theorem norm_Dfw_hmul_gauge_le {n : ℕ} [NeZero n] {U : Config N n}
    {v : Site n → GLN} (hv : ∀ x, v x ∈ G.carrier) {χ : Site n → ℝ}
    {f : Form0 N n} {x : Site n} {l : Fin 4} {a P : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hχ : ‖χ (x + unit _ l)‖ ≤ 1)
    (hd : |χ (x + unit _ l) - χ x| ≤ 2 ^ 10 * a)
    (hu : χ (x + unit _ l) ≠ 0 → ‖(U.gauge v l x : Mat) - 1‖ ≤ a)
    (hf : ‖f x‖ ≤ P ∧ ‖f (x + unit _ l)‖ ≤ P ∧ ‖Dfw 1 U l f x‖ ≤ a * P) :
    ‖Dfw 1 1 l (hmul χ (AdF0 v f)) x‖ ≤ 1029 * a * P := by
  have hP := (norm_nonneg _).trans hf.1
  rw [WalkLocal.Dfw_hmul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, norm_smul, Complex.norm_real, Real.norm_eq_abs
    (χ _ - χ _), AdF0, G.opNorm_Ad (hv x)]
  have h₁ : ‖χ (x + unit _ l)‖ * ‖Dfw 1 1 l (AdF0 v f) x‖ ≤ 5 * a * P := by
    by_cases he : χ (x + unit _ l) = 0
    · rw [he, norm_zero, zero_mul]; positivity
    refine (mul_le_of_le_one_left (norm_nonneg _) hχ).trans ?_
    have h₂ := norm_Dfw_one_sub_le ha' (hu he)
      (f := AdF0 v f) (M := P) (by rw [AdF0, G.opNorm_Ad (hv _)]; exact hf.2.1)
    refine (norm_le_norm_add_norm_sub (Dfw 1 (U.gauge v) l (AdF0 v f) x) _).trans ?_
    refine (add_le_add (b := a * P) ?_ h₂).trans_eq (by ring)
    rw [Dfw_gauge, AdF0, G.opNorm_Ad (hv x)]
    exact hf.2.2
  exact (add_le_add h₁ (mul_le_mul hd hf.1 (norm_nonneg _) (by positivity))).trans_eq (by ring)

/-- The pairing with one column of the local tensor divergence, on the torus
(Supplement `lem:tensor-divergence`(ii)). -/
private theorem norm_pair0_tensor_le {Z : Set (Tor (ellT T.A.L T.A.mT))} (i : Fin 4)
    (f : Form0 N A₀) (g : Form1 N A₀) {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ x, f x ≠ 0 → ∃ p ∈ Z, dist (T.A.ef x) p ≤ 2 * a0 T.A)
    (hg : ∀ x₀, (∃ p ∈ Z, dist (T.A.ef x₀) p ≤ T.spacing) →
      ∃ v Υ q, T.IsTensorFormNear g v Υ q x₀ (7 / 4 * T.spacing) 1 M ratio)
    (P : Site A₀ → ℝ)
    (hf : ∀ l x, ‖f x‖ ≤ P x ∧ ‖f (x + unit _ l)‖ ≤ P x ∧
      ‖Dfw 1 T.quadA.U l f x‖ ≤ ratio * P x) :
    ‖pair0 (aC T.A) f (g i)‖ ≤
      (a0 T.A) ^ 4 * (162 * (4 * 1029 + 1) * (M / T.spacing ^ 3) * ratio) * ∑ x, P x := by
  classical
  have := ChangeOfBase.neZero_hS T.A
  have := ChangeOfBase.neZero_mT T.A
  let d : CubeGrid A₀ := (ChangeOfBase.grid (hS T.A) T.A.mT T.A.k).cells T.n T.n_le
  have hside : d.side = T.A.L ^ T.n := congrArg (· ^ T.n) (L_eq T.A).symm
  have hsize : 28 ≤ d.side := hside.symm ▸ T.setting.L_ge.trans
    (Nat.le_self_pow (by have := T.one_le_n; omega) _)
  have ha := a0_pos T.A
  have ht := T.spacing_pos
  have he : (d.side : ℝ) * a0 T.A = T.spacing := by rw [hside, Nat.cast_pow]; rfl
  have hat : 28 * a0 T.A ≤ T.spacing := he ▸
    mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) ha.le
  let I := univ.filter fun j ↦ ∃ p ∈ Z, dist (T.A.ef (d.centre j)) p ≤ T.spacing
  have hI : I ⊆ d.inner univ := fun _ _ ↦ mem_inner.2 (subset_univ _)
  let χ := d.tensorPartition univ
  have hloc {x j} (hx : χ j x ≠ 0) : 6 * dist (T.A.ef x) (T.A.ef (d.centre j)) ≤
      5 * T.spacing := by
    rw [WalkFamilies.dist_ef_eq, ← he, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast six_mul_dinf_centre_le_of_tensorPartition_ne_zero hx) ha.le
  have hsum x (hx : f x ≠ 0) : ∑ j ∈ I, χ j x = 1 := by
    rw [← sum_tensorPartition (d := d) isUnion_univ (by omega)
      (subset_siteNbhd univ 1 (mem_univ x))]
    refine sum_subset hI fun j _ hj ↦ by_contra fun h ↦ hj ?_
    obtain ⟨p, hp, hd⟩ := hs x hx
    exact mem_filter.2 ⟨mem_univ _, p, hp, by
      linarith [hloc h, dist_triangle (T.A.ef (d.centre j)) (T.A.ef x) p,
        dist_comm (T.A.ef x) (T.A.ef (d.centre j))]⟩
  choose! v Υ q hv using fun j (hj : j ∈ I) ↦ hg (d.centre j) (mem_filter.1 hj).2
  let F := fun j ↦ hmul (χ j) (AdF0 (v j) f)
  let term := fun j x ↦ (∑ l, ntr (Dfw (aC T.A) 1 l (F j) x * Υ j l i x)) +
    ntr (F j x * q j i x)
  -- Move the divergence in each cell to the localised test field.
  have hpair : pair0 (aC T.A) f (g i) = (aC T.A) ^ 4 * ∑ x, ∑ j ∈ I, term j x := by
    let A := fun j ↦ Ds1 (aC T.A) 1 (fun l ↦ Υ j l i)
    calc _ = ∑ j ∈ I, pair0 (aC T.A) (F j) (fun x ↦ A j x + q j i x) := by
            unfold pair0
            rw [sum_comm (s := I)]
            refine sum_congr rfl fun x _ ↦ ?_
            by_cases hx : f x = 0
            · simp [F, hmul, hx, AdF0, Ad, ntr]
            rw [← mul_sum]
            congr 1
            have hx' : (∑ j ∈ I, (χ j x : ℂ)) = 1 := by exact_mod_cast hsum x hx
            conv_lhs => rw [← one_mul (ntr _), ← hx', sum_mul]
            refine sum_congr rfl fun j hj ↦ ?_
            by_cases hh : χ j x = 0
            · simp [F, hmul, hh, ntr]
            dsimp only
            rw [show A j x + q j i x = Ad (v j x) (g i x) from
              ((hv j hj).eq i x (by linarith [hloc hh])).symm]
            unfold F hmul AdF0
            rw [smul_mul_assoc, ntr_smul, ntr_Ad_mul, Ad_inv_Ad]
         _ = _ := by
            rw [sum_comm, mul_sum]
            refine sum_congr rfl fun j hj ↦ ?_
            unfold A
            rw [pair0_add_right', ← pair1_D0]
            simp only [term, pair1, D0, pair0, sum_add_distrib, mul_add, mul_sum]
            rw [sum_comm]
  have hr : ratio ≤ 1 / 2 := (div_le_iff₀ ht).2 (by linarith)
  have hχ (x : Site A₀) := subset_siteNbhd univ 1 (mem_univ x)
  rw [hpair, norm_mul, norm_pow, aC, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_assoc,
    mul_sum]
  refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun x _ ↦ ?_) (by positivity)
  have hp := (norm_nonneg _).trans (hf 0 x).1
  simp only [mul_assoc]
  refine norm_sum_le_of_support_subset (d.card_enlarge_pair_le x x) (by positivity)
    (fun j hj ↦ ?_) (fun j hj hn ↦ ?_)
  · have hm := hv j hj
    have hc := norm_tensorPartition_le (hI hj)
    let R := M / T.spacing ^ 3 * ratio * P x
    have hd (l) : ‖ntr (Dfw (aC T.A) 1 l (F j) x * Υ j l i x)‖ ≤ 1029 * R := by
      have hu : χ j (x + unit _ l) ≠ 0 →
          ‖(T.quadA.U.gauge (v j) l x : Mat) - 1‖ ≤ ratio := by
        intro hn
        have h := WalkFamilies.dist_ef_add_unit (S := T.A) x l
        refine (hm.flat l x ?_).2.trans_eq (one_mul _)
        linarith [hloc hn, dist_triangle_left (T.A.ef x) (T.A.ef (d.centre j))
          (T.A.ef (x + unit _ l))]
      have hdiff := abs_tensorPartition_sub_le isUnion_univ (by omega) (hI hj)
        (hχ _) (hχ _) (dinf_add_unit x l)
      have eq : 2 ^ 10 / (d.side : ℝ) = 2 ^ 10 * ratio := by
        have : 0 < (d.side : ℝ) := by exact_mod_cast d.side_pos
        rw [← he]; field_simp
      have h₁ := norm_Dfw_hmul_gauge_le hm.mem (by positivity) hr (hc _)
        (hdiff.trans_eq eq) hu (hf l x)
      change ‖Dfw 1 1 l (F j) x‖ ≤ _ at h₁
      rw [Dfw_one_eq (aC_ne T.A), norm_smul, aC, Complex.norm_real, Real.norm_of_nonneg ha.le] at h₁
      have h₂ := (le_div_iff₀' (pow_pos ht 3)).2 (hm.tensor_le l i x)
      refine (RetainedNear.norm_ntr_mul_op _ _).trans ?_
      exact (mul_le_mul ((le_div_iff₀' ha).2 h₁) h₂ (norm_nonneg _) (by positivity)).trans_eq
        (by unfold R; field_simp)
    have hq : ‖ntr (F j x * q j i x)‖ ≤ R := by
      by_cases hn : χ j x = 0
      · have hR : 0 ≤ R := by unfold R; positivity
        simpa [F, hmul, hn, ntr] using hR
      have h₁ : ‖F j x‖ ≤ P x := by
        unfold F hmul AdF0
        rw [norm_smul, Complex.norm_real, G.opNorm_Ad (hm.mem _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hc x)).trans (hf 0 x).1
      have h₂ := (le_div_iff₀' (pow_pos ht 3)).2 (hm.value_le i x (by linarith [hloc hn]))
      exact (RetainedNear.norm_ntr_mul_op _ _).trans
        ((mul_le_mul h₁ h₂ (norm_nonneg _) hp).trans_eq (by unfold R; ring))
    refine (norm_add_le _ _).trans
      ((add_le_add (norm_sum_le_of_le _ fun l _ ↦ hd l) hq).trans_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold R
    push_cast
    ring
  · have hz y (hy : dinf y x ≤ 1) : F j y = 0 := by
      have hn' : χ j y = 0 := by
        by_contra hh
        have := six_mul_dinf_centre_le_of_tensorPartition_ne_zero hh
        apply hn
        refine mem_union_left _ (cellDist_le_side_iff.mp ?_)
        unfold cellDist
        have := dinf_triangle x y (d.centre j)
        rw [dinf_comm] at hy
        omega
      simp [F, hmul, hn']
    simp [term, Dfw, hz x (by rw [dinf_self]; omega), fun l ↦ hz _ (dinf_add_unit x l), Ad, ntr]

variable (hG ν) in
/-- The value pairings in Supplement `prop:two-run-gradients` for a test field supported
on the run B bonds of `Z(σ)`. The bound for `qB` within `8a₀` and the tensor form of
`g = 𝓛ᵀqB - qA` near this set are assumed here (expected from the local products in
`prop:two-run-gradients` for `μ₁`, and from `def:two-run-step` with `g = 0` for `μ₂`). -/
theorem exists_pair_value_sub_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ (y₀ : Bp T.shift.fine), ∀ w ∈ retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ),
      ∀ (qB : Form1 N (SequenceAverages.N0 T.shift.fine)) (g : Form1 N (SequenceAverages.N0 T.A))
        {M : ℝ}, 0 ≤ M →
        (∀ μ z, (∃ p ∈ T.zB Yc σ, dist (T.shift.fine.ef z) p ≤ 8 * a0 T.A) →
          T.spacing ^ 3 * ‖qB μ z‖ ≤ M) →
        (∀ x₀, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x₀) p ≤ T.spacing) →
          ∃ v Υ q, T.IsTensorFormNear g v Υ q x₀ (7 / 4 * T.spacing) 1 M (a0 T.A / T.spacing)) →
        ‖pairForm1 (aC T.shift.fine) w qB -
            pairForm1 (aC T.A) (T.shift.fieldMap T.quadB.U w)
              (firstFormLiftT (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U qB - g)‖ ≤
          C * (a0 T.A / T.spacing) * M * T.weightedNormB y₀ w := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_value_bounds hG ν hGc
  let D := Real.exp (2 * ν.θ) * (2 / (1 - Real.exp (-(ν.θ / 4)))) ^ 4
  let K : ℝ := 162 * (4 * 1029 + 1)
  have hK : 0 ≤ K := by unfold K; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨c, hc, 4 * (1 + K * (ν.L : ℝ) ^ 4) * C * D, by positivity, ?_⟩
  intro T hT Yc σ s hs y₀ w hw qB g M hM hq hg
  obtain ⟨hf, ha⟩ := H T hT Yc σ s hs y₀ w hw
  have ht := T.spacing_pos
  have hw' := T.weightedNormB_nonneg y₀ w
  have ha₀ := a0_pos T.A
  have hb := a0_pos T.shift.fine
  let X := T.shift.fieldMap T.quadB.U w
  let Y : Form1 N (SequenceAverages.N0 T.shift.fine) := lift[T.A,T.quadB.U] X
  let P := C * T.weightedNormB y₀ w / T.spacing
  let R := (a0 T.A / T.spacing) * P * (M / T.spacing ^ 3)
  have hR : 0 ≤ R := by unfold R P; positivity
  have hsum : ∑ x, T.decayB y₀ (T.fineBase x) ≤ ∑ z, T.decayB y₀ z := by
    have hinj : Function.Injective T.fineBase :=
      (up_injective (hS T.A) T.A.mT _ _ T.A.k.succ_pos).comp
        (Site.cast_injective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0).symm)
    refine (sum_map univ ⟨T.fineBase, hinj⟩ (T.decayB y₀)).symm.trans_le ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ ↦ (T.decayB_pos _ _).le
  have hB i : ‖pair0 (aC T.shift.fine) ((w - Y) i) (qB i)‖ ≤
      (a0 T.shift.fine) ^ 4 * R * ∑ z, T.decayB y₀ z := by
    rw [mul_sum]
    refine norm_sum_le_of_le _ fun z _ ↦ ?_
    rw [norm_mul, norm_pow, aC, Complex.norm_real, Real.norm_of_nonneg hb.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((RetainedNear.norm_ntr_mul_op _ _).trans ?_)
      (by positivity)
    have := T.decayB_pos y₀ z
    by_cases hz : w i z - Y i z = 0
    · simpa only [Pi.sub_apply, hz, norm_zero, zero_mul] using mul_nonneg hR this.le
    obtain ⟨h, h'⟩ := hf i z hz
    exact (mul_le_mul h' ((le_div_iff₀' (pow_pos ht 3)).2 (hq i z h))
      (norm_nonneg _) (by positivity)).trans_eq (by unfold R P; ring)
  have hA i : ‖pair0 (aC T.A) (X i) (g i)‖ ≤
      (a0 T.A) ^ 4 * (K * R) * ∑ z, T.decayB y₀ z := by
    refine (T.norm_pair0_tensor_le i (X i) g hM (fun _ ↦ T.near_of_fieldMap_ne_zero w hw)
      hg (fun x ↦ P * T.decayB y₀ (T.fineBase x)) (ha i)).trans ?_
    rw [← mul_sum, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
    unfold K R
    exact le_of_eq (by ring)
  have he : pairForm1 (aC T.A) X (firstFormLiftT (h := hS T.A) (m := T.A.mT)
      (k := T.A.k) T.quadB.U qB) = pairForm1 (aC T.shift.fine) Y qB := by
    rw [pairForm1_symm, T.pairForm1_firstFormLiftT, pairForm1_symm]
  rw [map_sub, he, ← sub_add, ← LinearMap.sub_apply, ← map_sub, pairForm1_apply, pairForm1_apply]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sum_le_of_le _ fun i _ ↦ hB i)
    (norm_sum_le_of_le _ fun i _ ↦ hA i)).trans ?_)
  rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (T.sum_decayB_le y₀)
    (show 0 ≤ 4 * (1 + K * (ν.L : ℝ) ^ 4) * C * (a0 T.A / T.spacing) * M *
      T.weightedNormB y₀ w by positivity) |>.trans_eq ?_)
  · unfold R P
    rw [T.shift.a0_eq_mul_a0_fine, T.L_eq]
    push_cast
    exact le_of_eq (by ring)
  · unfold D
    ring

end CoreLean.WilsonLoop.TwoRunStep
