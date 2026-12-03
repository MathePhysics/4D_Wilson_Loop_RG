import CoreLean.WalkScalarDirichletFirstSup
import CoreLean.WalkScalarDirichletMixedSupEnd

/-! The mixed scalar pointwise bound for walks on a retained domain. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay
  SFBounds SFBox CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

set_option maxHeartbeats 7600000 in
-- The local end factor and the full walk are expressed using the same compression.
/-- The mixed walk estimate with a first-output functional bounded by
the block suprema of the source to the first factor. -/
theorem scalar_dirichlet_walk_mixed_of_first_bound (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ B_w B_e : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hW : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hB_w : 0 < B_w) (hB_e : 0 ≤ B_e) (hcoef : Cw S N (dsf0 S) α C₁ C₂ ≤ B_w)
    (hsum : (S.toContSeq).r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (t : Bool) (ν : Fin 4)
    (q₀ qn : Cube) (l : List Cube) (y y' : Bp S)
    (Φ : Form → ℝ) {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hFirst : let H := hCDir (N := N) S hM hR hD q₀
      let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q₀))
        (scalarCubeOp hM hR hme heM hD U q₀)
      ∀ v, Φ ((H * G * H) v) ≤ (K₀ * (S.L : ℝ) ^ S.toDomSeq.sc y.1) *
        ∑ z ∈ ptsB hM hR q₀, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) * nrmB S v z)
    {β A B : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1 / 2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hLast : Real.sqrt N * KEu S S N (dsf0 S) α β C₁ C₂ ≤ B_e / (S.L : ℝ) ^ S.mM)
    (f : Form)
    (hf : ∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y'.1 ≤ (Blocks.dinf z y'.1 : ℝ) → f z = 0)
    (hfA : ∀ z, ‖f z‖ ≤ A)
    (hfB : Transports.holderNorm S.L (S.toDomSeq.sc y'.1) U β (fun (_ : Unit) => f) ≤ B)
    (Dω : ℝ) (hDω : WalksG.IsLow (ptsB hM hR) (fun (x z : Bp S) => S.dF x.1 z.1)
      (l ++ [qn]) y y' Dω) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let b := B_w / (S.L : ℝ) ^ S.mM
    let c := (S.toContSeq).c1 (3 / 8) (dsf0 S)
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    Φ (WalksG.walkTerm Δ H G q₀ (l ++ [qn]) (Dd t U ν f)) ≤
      (K₀ * S.L * (B_e / B_w)) * (b * c) ^ (l.length + 1) *
        Real.exp (-((7 / 8 * dsf0 S - ε) / 2 * Dω)) * (B + 3 * A) := by
  classical
  dsimp only
  let P : Op := piD (S.ef ⁻¹' ΩD)
  let H := hCDir (N := N) S hM hR hD
  let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let F (q : Cube) := H q * G q * H q
  let E (q : Cube) := P * (WalksG.Kp Δ (H q) * G q * H q)
  let d (w z : Bp S) := S.dF w.1 z.1
  let p (z : Bp S) := (S.L : ℝ) ^ S.toDomSeq.sc z.1
  let δ := dsf0 S
  let ρ := 7 / 8 * δ
  let b := B_w / (S.L : ℝ) ^ S.mM
  let b_e := B_e / (S.L : ℝ) ^ S.mM
  let c := (S.toContSeq).c1 (3 / 8) δ
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let W := B + 3 * A
  let μ := E qn (Dd t U ν f)
  let K := K₀ * p y
  have hδ : 0 < δ := dsf0_pos S
  have hLp : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hp (z : Bp S) : 0 < p z := pow_pos hLp _
  have hb : 0 ≤ b := div_nonneg hB_w.le (pow_nonneg hLp.le _)
  have hbe : 0 ≤ b_e := div_nonneg hB_e (pow_nonneg hLp.le _)
  have hW₀ : 0 ≤ W := by dsimp only [W]; positivity
  have hε : 0 ≤ ε := div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  have hε' : ε ≤ δ / 8 := logL_div_le S hδ ((r1_716_le S hδ).trans hsum)
  have hρε : 0 < ρ - ε := by dsimp only [ρ]; linarith only [hδ, hε']
  have hsum' (z : Bp S) : (∑ w : Bp S, Real.exp (-((ρ - ε) / 2 * d z w))) ≤ c := by
    refine (Finset.sum_le_sum fun w _ => Real.exp_le_exp.2 ?_).trans (hsum_inst38 S hsum z)
    change -((7 / 8 * δ - ε) / 2 * d z w) ≤ -(3 / 8 * δ * d z w)
    have hd := S.dF_nonneg z.1 w.1
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hε']) hd)
  have hK : 0 ≤ K := mul_nonneg hK₀ (hp y).le
  have hF (v : Form) : Φ (F q₀ v) ≤ K * ∑ z ∈ ptsB hM hR q₀, Real.exp (-(ρ * d y z)) * nrmB S v z :=
    hFirst v
  have hE (q : Cube) : WalksG.FBound (nrmB S) d ρ
      (fun v => E q v) (ptsB hM hR q) (fun _ => b) :=
    (scalar_dirichlet_walk_block_factors hM hR hme heM hD U hM₃ hC₁ hLip hC₂ hSecond
      (fun q hq => ⟨(hframe q hq).choose⟩) hB_w.le hcoef q).2
  have hμ (z : Bp S) (hz : z ∈ ptsB hM hR qn) :
      nrmB S μ z ≤ (b_e * (p z)⁻¹) * Real.exp (-(ρ * d y' z)) * W := by
    have hnon : 0 ≤ (b_e * (p z)⁻¹) * Real.exp (-(ρ * d y' z)) * W :=
      mul_nonneg (mul_nonneg (mul_nonneg hbe (inv_nonneg.mpr (hp z).le)) (Real.exp_pos _).le) hW₀
    apply nrmB_le_of hnon
    intro x hx
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD qn
    swap
    · have hz₀ : H qn = 0 := inactive_scalar_cutoff hM hR hD qn hq
      have hμ₀ : μ = 0 := by simp [μ, E, hz₀]
      simpa only [hμ₀, Pi.zero_apply, norm_zero] using hnon
    by_cases hy' : y'.1 ∈ ptsQt hM hR (q := qn)
    swap
    · have hcut : H qn (Dd t U ν f) = 0 :=
        scalar_dirichlet_cutoff_source_Dd_zero hM hR hD U y'.2 hy' hf t ν
      have hμ₀ : μ = 0 := by simp [μ, E, hcut]
      simpa only [hμ₀, Pi.zero_apply, norm_zero] using hnon
    by_cases hxR : x ∈ S.ef ⁻¹' ΩD
    swap
    · have hμ₀ : μ x = 0 := by
        change piD (S.ef ⁻¹' ΩD) _ x = 0
        rw [piD_apply, ite_eq_right hxR]
      simpa only [hμ₀, norm_zero] using hnon
    obtain ⟨F, hbond⟩ := hframe qn hq
    have ht := scalar_dirichlet_walk_end_mixed_sup hM hR hme heM hD U hM₃ hq
      hC₁ hLip hC₂ hSecond F (hW qn hq) hbond t ν ((mem_ptsB hM hR).mp hz) hy'
      hx hxR hβ₀ hβ₁ hA hB f hf hfA hfB
    change p z * ‖μ x‖ ≤ Real.sqrt N *
      KEu (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) S N δ α β C₁ C₂ * W *
        Real.exp (-(ρ * d z y')) at ht
    rw [show KEu (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) S N δ α β C₁ C₂ =
      KEu S S N δ α β C₁ C₂ from rfl, show d z y' = d y' z from S.dF_comm z.1 y'.1] at ht
    have ht' := ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hLast hW₀) (Real.exp_pos _).le)
    calc
      ‖μ x‖ ≤ b_e * W * Real.exp (-(ρ * d y' z)) / p z :=
        (le_div_iff₀ (hp z)).2 (by rw [mul_comm]; exact ht')
      _ = _ := by simp only [div_eq_mul_inv]; ring
  let B₀ := b_e * S.L * (p y)⁻¹
  have hB₀ : 0 ≤ B₀ := mul_nonneg (mul_nonneg hbe hLp.le) (inv_nonneg.mpr (hp y).le)
  have hμ' (z : Bp S) (hz : z ∈ ptsB hM hR qn) :
      nrmB S μ z ≤ B₀ * Real.exp (ε * d y z) * Real.exp (-(ρ * d y' z)) * W := by
    have hscale := (pow_sc_le_dF S y.1 z.1).2
    change (p z)⁻¹ ≤ S.L * (p y)⁻¹ * Real.exp (ε * d y z) at hscale
    refine (hμ z hz).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hscale hbe) (Real.exp_pos _).le) hW₀).trans_eq ?_
    dsimp only [B₀]
    ring
  have hres := WalksG.walk_bound_phi_last1 (pts := ptsB hM hR) (d := d)
    (fun v z => nrmB_nonneg v z) (fun z w => S.dF_nonneg z.1 w.1)
    (fun z => S.dF_self z.1) (fun z w u => S.dF_triangle z.1 w.1 u.1)
    (fun z w => S.dF_comm z.1 w.1) hε hρε Φ
    (fun q v => F q v) (fun q v => E q v) hK hb q₀ y hF hE hsum' l qn μ y' hB₀ hW₀
    (fun z => (hE qn (Dd t U ν f) z).1) hμ' Dω hDω
  rw [scalar_dirichlet_walk_apply_with_compression hM hR hme heM hD U]
  change Φ (F q₀ (WalksG.applyE (fun q v => E q v) (l ++ [qn]) (Dd t U ν f))) ≤ _
  rw [WalksG.applyE_snoc]
  refine hres.trans_eq ?_
  change K * (b * c) ^ l.length * (c * B₀ * W) * Real.exp (-((ρ - ε) / 2 * Dω)) =
    (K₀ * S.L * (B_e / B_w)) * (b * c) ^ (l.length + 1) *
      Real.exp (-((ρ - ε) / 2 * Dω)) * W
  dsimp only [K, B₀]
  rw [pow_succ]
  dsimp only [b, b_e]
  field_simp [(hp y).ne', hLp.ne', hB_w.ne']

set_option maxHeartbeats 3200000 in
-- The pointwise first factor is the block supremum instance of the mixed walk estimate.
/-- The mixed pointwise bound for every positive retained scalar
walk length and either sign at either end. -/
theorem scalar_dirichlet_walk_mixed_sup (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ B_w B_e : ℝ} (hα : 0 ≤ α) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hW : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hB_w : 0 < B_w) (hB_e : 0 ≤ B_e) (hcoef : Cw S N (dsf0 S) α C₁ C₂ ≤ B_w)
    (hsum : (S.toContSeq).r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (s : Bool) (κ : Fin 4) (t : Bool) (ν : Fin 4)
    (q₀ qn : Cube) (l : List Cube) (y y' : Bp S)
    {β A B : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1 / 2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hLast : Real.sqrt N * KEu S S N (dsf0 S) α β C₁ C₂ ≤ B_e / (S.L : ℝ) ^ S.mM)
    (f : Form)
    (hf : ∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y'.1 ≤ (Blocks.dinf z y'.1 : ℝ) → f z = 0)
    (hfA : ∀ z, ‖f z‖ ≤ A)
    (hfB : Transports.holderNorm S.L (S.toDomSeq.sc y'.1) U β (fun (_ : Unit) => f) ≤ B)
    (Dω : ℝ) (hDω : WalksG.IsLow (ptsB hM hR) (fun (x z : Bp S) => S.dF x.1 z.1)
      (l ++ [qn]) y y' Dω) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    let b := B_w / (S.L : ℝ) ^ S.mM
    let c := (S.toContSeq).c1 (3 / 8) (dsf0 S)
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    nrmB S (Dd s U κ (WalksG.walkTerm Δ H G q₀ (l ++ [qn]) (Dd t U ν f))) y ≤
      (Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 * S.L * (B_e / B_w)) * (b * c) ^ (l.length + 1) *
        Real.exp (-((7 / 8 * dsf0 S - ε) / 2 * Dω)) * (B + 3 * A) := by
  let Φ (g : Form) := nrmB S (Dd s U κ g) y
  let K := Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _)
    (scalar_walk_first_sup_coeff_nonneg S N 0 (dsf0_pos S).le hα hC₁)
  refine scalar_dirichlet_walk_mixed_of_first_bound hM hR hme heM hD U hM₃ hC₁ hLip hC₂ hSecond
    hframe hW hB_w hB_e hcoef hsum t ν q₀ qn l y y' Φ hK ?_ hβ₀ hβ₁ hA hB hLast f hf hfA hfB Dω hDω
  intro H G g
  have hC := scalar_walk_first_sup_coeff_nonneg S N (S.toDomSeq.sc y.1) (dsf0_pos S).le hα hC₁
  have hb := scalar_dirichlet_first_Dd_sup_blocks hM hR hme heM hD U hM₃ hC₁ hLip hframe s κ q₀ g y hC
  have hCscale : Cuw1 S S N (dsf0 S) α C₁ (S.toDomSeq.sc y.1) =
      Cuw1 S S N (dsf0 S) α C₁ 0 * (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by simp [Cuw1]
  refine hb.trans_eq ?_
  rw [hCscale]
  dsimp only [K]
  ring

omit [NeZero N] in
lemma holderNorm_le_at_smaller_exponent {n : ℕ} [NeZero n] (U : Config N n)
    {L : ℕ} (hL : 0 < L) (j : ℕ) {β γ : ℝ} (h : β ≤ γ) (f : Site n → Mat) :
    Transports.holderNorm L j U β (fun (_ : Unit) => f) ≤
      Transports.holderNorm L j U γ (fun (_ : Unit) => f) := by
  refine (Transports.holderNorm_le_iff (β := β) (f := fun (_ : Unit) => f)
    (U := U) (L := L) (j := j) Transports.holderNorm_nonneg).2 ?_
  intro i x z path hne hd hpath
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  let r := (Blocks.d1 x z : ℝ) / (L : ℝ) ^ j
  have hr : 0 < r := div_pos (by exact_mod_cast Transports.d1_pos hne) (pow_pos hL' _)
  have hr₁ : r ≤ 1 := (div_le_one (pow_pos hL' _)).2 (by exact_mod_cast hd)
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hr hr₁
    (neg_le_neg h)) (norm_nonneg _)).trans ?_
  exact Transports.le_holderNorm (β := γ) (U := U) (L := L) (j := j) (f := fun (_ : Unit) => f) i hne hd hpath

set_option maxHeartbeats 3400000 in
-- The zero-length term uses the empty product and the clipped first factor.
/-- The mixed pointwise bound for the retained scalar walk of length zero. -/
theorem scalar_dirichlet_walk_empty_mixed_sup (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α δ C K₀ : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ a b, |prof a - prof b| ≤ C * |a - b|)
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α δ, ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hW : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q))
    (s : Bool) (κ : Fin 4) (t : Bool) (ν : Fin 4) (q : Cube) (y y' : Bp S)
    {β A B : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1 / 2) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK₀ : 0 ≤ K₀) (hK : Real.sqrt N * KDu S S N δ α β C ≤ K₀)
    (f : Form)
    (hf : ∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y'.1 ≤ (Blocks.dinf z y'.1 : ℝ) → f z = 0)
    (hfA : ∀ z, ‖f z‖ ≤ A)
    (hfB : Transports.holderNorm S.L (S.toDomSeq.sc y'.1) U β (fun (_ : Unit) => f) ≤ B) :
    let H := hCDir (N := N) S hM hR hD
    let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let Δ := DeltaS S.toDomSeq U (Wf S U)
    nrmB S (Dd s U κ (WalksG.walkTerm Δ H G q [] (Dd t U ν f))) y ≤
      K₀ * (B + 3 * A) * Real.exp (-(7 / 8 * δ * S.dF y.1 y'.1)) := by
  classical
  let H := hCDir (N := N) S hM hR hD q
  let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let v := Dd t U ν f
  let L : Op := DdL s U κ * (H * G * H)
  have hn : 0 ≤ K₀ * (B + 3 * A) * Real.exp (-(7 / 8 * δ * S.dF y.1 y'.1)) := by positivity
  simp only [WalksG.walkTerm, List.map_nil, List.prod_nil, mul_one]
  change nrmB S (L v) y ≤ _
  apply nrmB_le_of hn
  intro x hx
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  swap
  · have h := inactive_scalar_cutoff (N := N) hM hR hD q hq
    have hz : L v = 0 := by simp [L, H, h]
    simpa only [hz, Pi.zero_apply, norm_zero] using hn
  by_cases hy : y ∈ ptsB hM hR q
  swap
  · have hz : L v x = 0 := derivative_cutoff_out hM hR hD U s κ q y hy (G (H v)) hx
    simpa only [hz, norm_zero] using hn
  by_cases hy' : y'.1 ∈ ptsQt hM hR (q := q)
  swap
  · have hcut : H v = 0 := scalar_dirichlet_cutoff_source_Dd_zero hM hR hD U y'.2 hy' hf t ν
    have hz : L v = 0 := by simp [L, hcut]
    simpa only [hz, Pi.zero_apply, norm_zero] using hn
  obtain ⟨F, hbond⟩ := hframe q hq
  have h := scalar_dirichlet_walk_single_mixed_sup hM hR hme heM hD U hM₃ hq hC hLip
    F (hW q hq) hbond s κ t ν ((mem_ptsB hM hR).mp hy) hy' hx hβ₀ hβ₁ hA hB f hf hfA hfB
  change ‖L v x‖ ≤ _ at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity))
    (Real.exp_pos _).le)

/-- The pointwise coefficient for the empty and positive-length mixed walks. -/
noncomputable def scalarMixedPointwiseCoeff (S : SeqDom) (N : ℕ)
    (α γ C₁ C₂ B_w : ℝ) : ℝ :=
  let β := min γ (1 / 2)
  let δ := dsf0 S
  let B_e := max 0 (Real.sqrt N * KEu S S N δ α β C₁ C₂) * (S.L : ℝ) ^ S.mM
  max (max 0 (Real.sqrt N * KDu S S N δ α β C₁))
    (Real.sqrt N * Cuw1 S S N δ α C₁ 0 * S.L * (B_e / B_w))

set_option maxHeartbeats 4900000 in
-- The positive and empty walks use the same distance exponent and the original source modulus.
/-- The mixed pointwise bound with one estimate for every walk length
and every positive source Hölder exponent. -/
theorem scalar_dirichlet_walk_mixed_sup_all_lengths (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ B_w : ℝ} (hα : 0 ≤ α) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hW : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hB_w : 0 < B_w) (hcoef : Cw S N (dsf0 S) α C₁ C₂ ≤ B_w)
    (hsum : (S.toContSeq).r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {γ : ℝ} (hγ : 0 < γ) :
    let B₀ := scalarMixedPointwiseCoeff S N α γ C₁ C₂ B_w
    0 ≤ B₀ ∧ ∀ (s : Bool) (κ : Fin 4) (t : Bool) (ν : Fin 4)
      (q : Cube) (l : List Cube) (y y' : Bp S) (f : Form) {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      (∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y'.1 ≤ (Blocks.dinf z y'.1 : ℝ) → f z = 0) →
      (∀ z, ‖f z‖ ≤ A) →
      Transports.holderNorm S.L (S.toDomSeq.sc y'.1) U γ (fun (_ : Unit) => f) ≤ B →
      ∀ Dω : ℝ, WalksG.IsLow (ptsB hM hR) (fun (x z : Bp S) => S.dF x.1 z.1) l y y' Dω →
        let H := hCDir (N := N) S hM hR hD
        let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
          (scalarCubeOp hM hR hme heM hD U q)
        let Δ := DeltaS S.toDomSeq U (Wf S U)
        let b := B_w / (S.L : ℝ) ^ S.mM
        let c := (S.toContSeq).c1 (3 / 8) (dsf0 S)
        let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
        nrmB S (Dd s U κ (WalksG.walkTerm Δ H G q l (Dd t U ν f))) y ≤
          B₀ * (b * c) ^ l.length * Real.exp (-((7 / 8 * dsf0 S - ε) / 2 * Dω)) * (B + 3 * A) := by
  let β := min γ (1 / 2)
  have hβ₀ : 0 < β := lt_min hγ (by norm_num)
  have hβ₁ : β ≤ 1 / 2 := min_le_right _ _
  let δ := dsf0 S
  let M := (S.L : ℝ) ^ S.mM
  let b := B_w / M
  let c := (S.toContSeq).c1 (3 / 8) δ
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let ρ := 7 / 8 * δ
  let B_e := max 0 (Real.sqrt N * KEu S S N δ α β C₁ C₂) * M
  let P₀ := max 0 (Real.sqrt N * KDu S S N δ α β C₁)
  let P₁ := Real.sqrt N * Cuw1 S S N δ α C₁ 0 * S.L * (B_e / B_w)
  have hδ : 0 < δ := dsf0_pos S
  have hM₀ : 0 < M := pow_pos (by exact_mod_cast S.Lpos) _
  have hb : 0 ≤ b := div_nonneg hB_w.le hM₀.le
  have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hB_e : 0 ≤ B_e := mul_nonneg (le_max_left _ _) hM₀.le
  have hLast : Real.sqrt N * KEu S S N δ α β C₁ C₂ ≤ B_e / M := by
    rw [show B_e / M = max 0 (Real.sqrt N * KEu S S N δ α β C₁ C₂) by
      dsimp only [B_e]
      exact mul_div_cancel_right₀ _ hM₀.ne']
    exact le_max_right _ _
  have hε : 0 ≤ ε := div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  have hε' : ε ≤ δ / 8 := logL_div_le S hδ ((r1_716_le S hδ).trans hsum)
  have hρ : 0 ≤ (ρ - ε) / 2 := by dsimp only [ρ]; linarith only [hδ, hε']
  change 0 ≤ max P₀ P₁ ∧ _
  refine ⟨le_max_of_le_left (le_max_left _ _), ?_⟩
  intro s κ t ν q l y y' f A B hA hB hf hfA hfB Dω hDω
  have hmod := (holderNorm_le_at_smaller_exponent U S.Lpos (S.toDomSeq.sc y'.1)
    (min_le_left γ (1 / 2)) f).trans hfB
  induction l using List.reverseRecOn with
  | nil =>
      have h := scalar_dirichlet_walk_empty_mixed_sup hM hR hme heM hD U hM₃
        hC₁ hLip hframe hW s κ t ν q y y' hβ₀ hβ₁ hA hB (le_max_left _ _) (le_max_right _ _)
        f hf hfA hmod
      refine h.trans ?_
      have hlow : Dω ≤ S.dF y.1 y'.1 := hDω
      have hρ' : (ρ - ε) / 2 ≤ ρ := by dsimp only [ρ]; linarith only [hδ, hε]
      have hexp : Real.exp (-(ρ * S.dF y.1 y'.1)) ≤ Real.exp (-((ρ - ε) / 2 * Dω)) :=
        Real.exp_le_exp.2 (neg_le_neg ((mul_le_mul_of_nonneg_left hlow hρ).trans
          (mul_le_mul_of_nonneg_right hρ' (S.dF_nonneg _ _))))
      simp only [List.length_nil, pow_zero, mul_one]
      change _ ≤ max P₀ P₁ * Real.exp (-((ρ - ε) / 2 * Dω)) * (B + 3 * A)
      exact (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_max_left P₀ P₁) (by positivity)) hexp
        (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  | append_singleton l qn _ =>
      have h := scalar_dirichlet_walk_mixed_sup hM hR hme heM hD U hM₃ hα hC₁ hLip hC₂
        hSecond hframe hW hB_w hB_e hcoef hsum s κ t ν q qn l y y' hβ₀ hβ₁ hA hB hLast
        f hf hfA hmod Dω hDω
      refine h.trans ?_
      simp only [List.length_append, List.length_singleton]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right P₀ P₁) (pow_nonneg (mul_nonneg hb hc) _))
        (Real.exp_pos _).le) (by positivity)

end CoreLean.WalkLocal
