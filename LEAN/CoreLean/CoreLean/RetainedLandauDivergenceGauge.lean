import CoreLean.RetainedLandauDivergenceScalar

/-! The arbitrary-weight divergence and gauge envelopes for the Landau vertex. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators
  PairConcrete Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => SequenceAverages.a0 S
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "a[" x "]" => vectorBlockSpacing S x
local notation "spacing[" y "]" => (a₀ * aB S y)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Gp[" hG "," V "," ΩD "]" =>
  Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
local notation "PD[" hG "," V "," ΩD "]" =>
  PsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)

private theorem landau_site_own_block (x : Fine) :
    a[x] = spacing[⟨bc S.toDomSeq x, bc_mem_detB S x⟩] := by
  unfold vectorBlockSpacing aB
  rw [sc_bc]

private theorem landau_weighted_field_nonneg (V : Config N (SequenceAverages.N0 S))
    (w : Bp S → ℝ) (hw : ∀ p, 0 < w p) (A : Forms) :
    0 ≤ landauFieldNorm V w A := by
  have h : 0 ≤ landauValueNorm w (-1) A := by
    refine le_trans ?_ (landauValue_sample_le w (-1) A 0 0)
    exact mul_nonneg (mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S 0).le _))
      (norm_nonneg _)
  exact h.trans (le_max_left _ _)

private theorem landau_backward_bond_transport (V : Config N (SequenceAverages.N0 S))
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    (x : Fine) (i : Fin 4) (Z : Mat) :
    ‖Ad (V.val ⟨x, i, false⟩) Z‖ ≤ 2 * ‖Z‖ := by
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hInside : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := by
    have h := dinf_lt_of_blk S (mem_blk_bc S x)
    exact_mod_cast h
  have hLen : ([⟨x, i, false⟩] : List (Bond (SequenceAverages.N0 S))).length ≤
      S.L ^ S.toDomSeq.sc y.1 := by
    simp only [List.length_singleton]
    exact pow_pos S.Lpos _
  simpa [Config.hol] using hTrans y x [⟨x, i, false⟩] (Or.inl hInside)
    ⟨rfl, trivial⟩ hLen Z

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2700000 in
-- A backward difference is a forward difference at its adjacent site, transported back.
/-- The weighted backward divergence needs the transport bound only
on the forward differences of the field being tested. -/
theorem retained_landau_Ds1_weighted_of_backward_transport
    (V : Config N (SequenceAverages.N0 S))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (w : Bp S → ℝ) (hw : landauWeightOfRate ρ w) (A : Forms)
    (hTransport : ∀ (i : Fin 4) (x : Fine),
      ‖Ad (V i (x-unit _ i))⁻¹ (Dfw (aC S) V i (A i) (x-unit _ i))‖ ≤
        2*‖Dfw (aC S) V i (A i) (x-unit _ i)‖) :
    ∀ x, landauSiteWeight w x * a[x]^2 * ‖Ds1L (aC S) V A x‖ ≤
      8 * (S.L : ℝ)^2 * Real.exp (6 * ρ) * landauFieldNorm V w A := by
  intro x
  let n := landauFieldNorm V w A
  let E := (S.L : ℝ)^2 * Real.exp (6 * ρ)
  have hTerm (i : Fin 4) :
      landauSiteWeight w x * a[x]^2 * ‖Dbw (aC S) V i (A i) x‖ ≤ 2 * E * n := by
    let z := x - unit _ i
    let f := Dfw (aC S) V i (A i) z
    obtain ⟨hW, hA'⟩ := landau_near_weight_spacing hρ hRM w hw x z
      ((d1_sub_unit_le x i).trans (by norm_num))
    have hf : landauSiteWeight w z * a[z]^2 * ‖f‖ ≤ n := by
      have h := landauValue_sample_le w (-2)
        (fun q : Fin 4 × Fin 4 => Dfw (aC S) V q.1 (A q.2)) (i, i) z
      rw [show -(-2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at h
      exact h.trans (le_max_right _ _)
    have hb : ‖Dbw (aC S) V i (A i) x‖ ≤ 2 * ‖f‖ := by
      rw [Dbw_eq_neg_Ad_Dfw, norm_neg]
      exact hTransport i x
    calc
      _ ≤ (Real.exp (6 * ρ) * landauSiteWeight w z) * ((S.L : ℝ) * a[z])^2 * (2 * ‖f‖) := by
        apply mul_le_mul _ hb (norm_nonneg _) _
        · exact mul_le_mul hW
            (pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le hA' 2) (sq_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (hw.1 _).le)
        · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hw.1 _).le) (sq_nonneg _)
      _ = (2 * E) * (landauSiteWeight w z * a[z]^2 * ‖f‖) := by dsimp only [E]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hf (by dsimp only [E]; positivity)
  change landauSiteWeight w x * a[x]^2 * ‖∑ i, Dbw (aC S) V i (A i) x‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
    (mul_nonneg (hw.1 _).le (sq_nonneg _))).trans ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => hTerm i).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [E, n]
    ring)

/-- The covariant divergence has order minus two in an arbitrary
Landau weight. The factor is the one-bond transport and its scale change. -/
theorem retained_landau_Ds1_weighted {G : GaugeGroup N} (hG : G.LieInput)
    (V : Config N (SequenceAverages.N0 S)) (hV : ∀ μ x, V μ x ∈ G.complexified)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (w : Bp S → ℝ) (hw : landauWeightOfRate ρ w)
    (A : Forms) (hA : ∀ μ x, A μ x ∈ G.lieC) :
    (∀ x, Ds1L (aC S) V A x ∈ G.lieC) ∧
    ∀ x, landauSiteWeight w x * a[x]^2 * ‖Ds1L (aC S) V A x‖ ≤
      8 * (S.L : ℝ)^2 * Real.exp (6 * ρ) * landauFieldNorm V w A := by
  let Lc := GaugeGroup.lieCSubmodule hG
  constructor
  · intro x
    change (∑ i, Dbw (aC S) V i (A i) x) ∈ Lc
    refine Lc.sum_mem fun i _ => ?_
    rw [Dbw_eq_neg_Ad_Dfw]
    refine Lc.neg_mem (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hV i (x - unit _ i))) ?_)
    exact Lc.smul_mem _ (Lc.sub_mem (GaugeGroup.Ad_mem_lieC hG (hV i _) (hA i _)) (hA i _))
  · exact retained_landau_Ds1_weighted_of_backward_transport V hρ hRM w hw A
      (fun i x => landau_backward_bond_transport V hTrans x i (Dfw (aC S) V i (A i) (x - unit _ i)))

private theorem landauScalarCompression_mem {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set Fine) (f : Scalars) (x : Fine) : piF0 hG D f x ∈ G.lieC := by
  by_cases hx : x ∈ D
  · rw [show piF0 hG D f x = piProj hG (f x) by simp [piF0, hx]]
    exact proj_mem hG _
  · rw [show piF0 hG D f x = 0 by simp [piF0, hx]]
    exact (G.lieCSubmodule hG).zero_mem

private theorem landau_order_two_of_bound {a M v : ℝ} (ha : 0 < a) (h : a^2 * v ≤ M) :
    v ≤ a^(-2 : ℝ) * M := by
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg_natCast, zpow_neg, zpow_natCast]
  exact (le_inv_mul_iff₀ (pow_pos ha 2)).mpr h

private theorem landau_mul_order_bound {a M v : ℝ} (ha : 0 < a) (k : ℕ)
    (h : v ≤ a^(-(k : ℝ)) * M) : a^k * v ≤ M := by
  rw [Real.rpow_neg_natCast, zpow_neg, zpow_natCast] at h
  exact (le_inv_mul_iff₀ (pow_pos ha k)).mp h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
-- The scalar compression is contractive on Lie-algebra-valued inputs.
/-- The supported scalar remainder preserves the weighted order of its
input, with the projection response added to the identity bound. -/
theorem retained_landau_scalar_remainder_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    {r ρ B₀ c M σ : ℝ} (hP : RetainedProjectionKernelClaims hG V ΩD r B₀)
    (w : Bp S → ℝ) (hw : landauWeightOfRate ρ w)
    (hScale : 4 * Real.log S.L ≤ ρ * RM) (hσ : |σ| ≤ 4)
    (hB₀ : 0 ≤ B₀) (hM : 0 ≤ M)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ρ) * dB S y p))) ≤ c)
    (t : Scalars) (ht : ∀ z, t z ∈ G.lieC)
    (hOrder : ∀ p z, z ∈ block[p] → w p * ‖t z‖ ≤ spacing[p]^σ * M) :
    let v := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) t
    let B := (S.L : ℝ)^(4 : ℝ) * B₀ * c
    (∀ z, v z ∈ G.lieC) ∧
    ∀ p z, z ∈ block[p] → w p * ‖v z‖ ≤ spacing[p]^σ * ((1 + B) * M) := by
  intro v B
  let P := PD[hG,V,ΩD]
  let C := piF0 hG (S.ef ⁻¹' ΩD)
  have hR : v = C t - P t := rfl
  have hPLie (z : Fine) : P t z ∈ G.lieC := by
    let F := Gp[hG,V,ΩD]
    let Q := Qpseq S (fun _ => True) logM V
    let Qs := QpseqStar S (fun _ => True) logM V
    let g := Qs (CompressedInverse.cinv (piB S hG (S.ef ⁻¹' ΩD)) (CompressedInverse.Mop F Q Qs) (Q (F t)))
    change F g z ∈ G.lieC
    have hSupp : C (F g) = F g :=
      (Gp_supp S hG V 1 (S.ef ⁻¹' ΩD) (fun _ => True) logM g).1
    rw [← hSupp]
    exact landauScalarCompression_mem hG (S.ef ⁻¹' ΩD) (F g) z
  refine ⟨?_, ?_⟩
  · intro z
    rw [hR, Pi.sub_apply]
    exact (G.lieCSubmodule hG).sub_mem (landauScalarCompression_mem hG (S.ef ⁻¹' ΩD) t z)
      (hPLie z)
  intro p z hz
  have hC : ‖C t z‖ ≤ ‖t z‖ := by
    by_cases h : z ∈ S.ef ⁻¹' ΩD
    · change ‖(S.ef ⁻¹' ΩD).indicator (fun s => piProj hG (t s)) z‖ ≤ _
      rw [Set.indicator_of_mem h, RelativeAverage.piProj_self hG (ht z)]
    · change ‖(S.ef ⁻¹' ΩD).indicator (fun s => piProj hG (t s)) z‖ ≤ _
      rw [Set.indicator_of_notMem h, norm_zero]
      exact norm_nonneg _
  have hTriangle : ‖v z‖ ≤ ‖t z‖ + ‖P t z‖ := by
    calc
      ‖v z‖ = ‖C t z - P t z‖ := by rw [hR, Pi.sub_apply]
      _ ≤ ‖C t z‖ + ‖P t z‖ := norm_sub_le (C t z) (P t z)
      _ ≤ ‖t z‖ + ‖P t z‖ := add_le_add hC (le_refl ‖P t z‖)
  have hPbound : w p * ‖P t z‖ ≤ B * spacing[p]^σ * M :=
    retained_landau_scalar_projection_weighted hG hP w hw hScale hσ
      hB₀ hM p z hz (hSum p) t ht hOrder
  calc
    _ ≤ w p * (‖t z‖ + ‖P t z‖) := mul_le_mul_of_nonneg_left hTriangle (hw.1 p).le
    _ ≤ spacing[p]^σ * M + B * spacing[p]^σ * M := by
      rw [mul_add]
      exact add_le_add (hOrder p z hz) hPbound
    _ = _ := by ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
-- Use the projection and scalar inverse in the same arbitrary determining-block weight.
/-- The gauge source, its retained remainder, and the scalar gauge
function have the orders used by the quantitative Landau vertex. -/
theorem retained_landau_gauge_weighted_envelopes {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r β₀ ε B₀ Bβ B'₀ B'β c : ℝ} (hr : 0 < r)
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hB₀ : 0 ≤ B₀) (hc : 0 ≤ c)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * (r / 8)) * dB S y p))) ≤ c)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    (hV : ∀ μ x, V μ x ∈ G.complexified)
    (A J : Forms) (hA : ∀ μ x, A μ x ∈ G.lieC) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let t := Ds1L (aC S) V A
    let v := RsD S hG d.inN d.log V 1 d.ΩD t
    let lam := dirichletGaugeFunction S hG d A
    let EL := (S.L : ℝ)^10 * Real.exp (r * (S.L : ℝ)^4)
    let Bg := (S.L : ℝ)^(4 : ℝ) * B₀ * c
    let LR := 8 * EL * (1 + Bg)
    let n := landauFieldNorm V w A
    ∀ x, landauSiteWeight w x * a[x]^2 * ‖t x‖ ≤ 8 * EL * n ∧
      landauSiteWeight w x * a[x]^2 * ‖v x‖ ≤ LR * n ∧
      landauSiteWeight w x * ‖lam x‖ ≤ Bg * LR * n ∧
      (∀ b κ, landauSiteWeight w x * a[x] * ‖physicalScalarDifference S V b κ lam x‖ ≤ Bg * LR * n) ∧
      landauSiteWeight w x * a[x]^2 * ‖Lap (aC S) V lam x‖ ≤ Bg * LR * n := by
  intro d t v lam EL Bg LR n x
  let center (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  obtain ⟨ht, hT⟩ := retained_landau_Ds1_weighted hG V hV hTrans (by positivity) hRM w hw A hA
  have hN : 0 ≤ n := landau_weighted_field_nonneg V w hw.1 A
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hBg : 0 ≤ Bg := by dsimp only [Bg]; positivity
  have hEL : 0 ≤ EL := by dsimp only [EL]; positivity
  have hLR : 0 ≤ LR := by dsimp only [LR]; positivity
  have hE : (S.L : ℝ)^2 * Real.exp (6 * (r / 8)) ≤ EL := by
    dsimp only [EL]
    refine mul_le_mul (pow_le_pow_right₀ hL (by norm_num)) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity)
    have hPow : (1 : ℝ) ≤ (S.L : ℝ)^4 := one_le_pow₀ hL
    linarith only [hr, mul_le_mul_of_nonneg_left hPow hr.le]
  have htSize (x : Fine) : landauSiteWeight w x * a[x]^2 * ‖t x‖ ≤ 8 * EL * n :=
    (hT x).trans (by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE
        (by norm_num : (0 : ℝ) ≤ 8)) hN
      exact (le_of_eq (by ring)).trans h)
  have hCenter (y : Bp S) (x : Fine) (hx : x ∈ block[y]) : center x = y :=
    Subtype.ext (bc_of_mem_blk S.toDomSeq y.2 hx)
  have hSpacing (y : Bp S) : 0 < spacing[y] := mul_pos (a0_pos S) (aB_pos S y)
  have hSp (y : Bp S) (x : Fine) (hx : x ∈ block[y]) : a[x] = spacing[y] := by
    change a[x] = spacing[y]
    exact (landau_site_own_block x).trans (congrArg (fun p : Bp S => spacing[p]) (hCenter y x hx))
  have hWt (y : Bp S) (x : Fine) (hx : x ∈ block[y]) : landauSiteWeight w x = w y :=
    congrArg w (hCenter y x hx)
  have htOrder (p : Bp S) (z : Fine) (hz : z ∈ block[p]) :
      w p * ‖t z‖ ≤ spacing[p]^(-2 : ℝ) * (8 * EL * n) := by
    refine landau_order_two_of_bound (hSpacing p) ?_
    have h := htSize z
    rw [hSp p z hz, hWt p z hz] at h
    exact (le_of_eq (by ring)).trans h
  obtain ⟨hvLie, hvBound⟩ := retained_landau_scalar_remainder_weighted hG hProp.projection
    w hw hScale (by norm_num : |(-2 : ℝ)| ≤ 4) hB₀ (by positivity : 0 ≤ 8 * EL * n)
    hSum t ht htOrder
  have hvOrder (p : Bp S) (z : Fine) (hz : z ∈ block[p]) :
      w p * ‖v z‖ ≤ spacing[p]^(-2 : ℝ) * (LR * n) := by
    exact (hvBound p z hz).trans_eq (by dsimp only [LR, Bg]; ring)
  have hSum' (y : Bp S) : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c := by
    refine (Finset.sum_le_sum fun p _ => Real.exp_le_exp.mpr ?_).trans (hSum y)
    nlinarith only [mul_nonneg hr.le (dB_nonneg S y p)]
  let y := center x
  have hx : x ∈ block[y] := mem_blk_bc S x
  obtain ⟨hValue, hGrad, hLap⟩ := retained_landau_scalar_green_weighted hG hProp.scalar w hw hScale
    (by norm_num : |(-2 : ℝ)| ≤ 4) hB₀ (mul_nonneg hLR hN) y x hx (hSum' y) v hvLie hvOrder
  have hSp' : a[x] = spacing[y] := hSp y x hx
  have hWt' : landauSiteWeight w x = w y := hWt y x hx
  refine ⟨htSize x, ?_, ?_, ?_, ?_⟩
  · rw [hSp', hWt']
    calc
      _ = spacing[y]^2 * (w y * ‖v x‖) := by ring
      _ ≤ _ := landau_mul_order_bound (hSpacing y) 2 (hvOrder y x hx)
  · rw [hWt']
    rw [show (-2 : ℝ) + 2 = 0 by norm_num, Real.rpow_zero, mul_one] at hValue
    exact hValue.trans_eq (by ring)
  · intro b κ
    rw [hSp', hWt']
    have hh := hGrad b κ
    rw [show (-2 : ℝ) + 1 = -1 by norm_num] at hh
    have hh' : w y * ‖physicalScalarDifference S V b κ lam x‖ ≤
        Bg * spacing[y]^(-1 : ℝ) * (LR * n) := hh
    calc
      _ = spacing[y]^1 * (w y * ‖physicalScalarDifference S V b κ lam x‖) := by rw [pow_one]; ring
      _ ≤ _ := landau_mul_order_bound (hSpacing y) 1 (by
        change _ ≤ spacing[y]^(-1 : ℝ) * (Bg * LR * n)
        exact hh'.trans_eq (by ring))
  · rw [hSp', hWt']
    have hh : w y * ‖Lap (aC S) V lam x‖ ≤ Bg * spacing[y]^(-2 : ℝ) * (LR * n) := hLap
    calc
      _ = spacing[y]^2 * (w y * ‖Lap (aC S) V lam x‖) := by ring
      _ ≤ _ := landau_mul_order_bound (hSpacing y) 2 (by
        change _ ≤ spacing[y]^(-2 : ℝ) * (Bg * LR * n)
        exact hh.trans_eq (by ring))

end

end CoreLean.WalkLocal
