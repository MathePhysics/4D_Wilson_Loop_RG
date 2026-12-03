import CoreLean.WalkScalarDirichletTransposeFactor
import CoreLean.WalkScalarDirichletFirstSup
import CoreLean.WalkTransposeDistance
import CoreLean.WalkTransT

/-! Pointwise and Holder estimates on the reversed scalar walk. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

set_option maxHeartbeats 2050000 in
-- In the reversed product the first approximation is the terminal factor.
/-- The terminal scalar Green factor with a signed source difference. -/
theorem scalar_dirichlet_transpose_terminal_sup (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α δ C₁ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α δ, ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (b : Bool) (κ : Fin 4) (q : Cube) (z : Bp S) (f : Form)
    (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → f x = 0)
    {A : ℝ} (hA : 0 ≤ A) (hfA : ∀ x, ‖f x‖ ≤ A) :
    let H := hCDir (N := N) S hM hR hD q
    let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let w := (H * G * H) (Dd b U κ f)
    ∀ y : Bp S, (y ∉ ptsB hM hR q → nrmB S w y = 0) ∧
      (y ∈ ptsB hM hR q → nrmB S w y ≤ Real.sqrt N * Cuw1 S S N δ α C₁ 0 *
        (S.L : ℝ) ^ S.toDomSeq.sc y.1 * Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * A) := by
  classical
  intro H G w y
  have hK := scalar_walk_first_sup_coeff_nonneg S N 0 hδ hα hC₁
  have hRhs : 0 ≤ Real.sqrt N * Cuw1 S S N δ α C₁ 0 * (S.L : ℝ) ^ S.toDomSeq.sc y.1 *
      Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * A := by positivity
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · refine le_antisymm (nrmB_le_of le_rfl fun x hx => ?_) (nrmB_nonneg _ _)
    have hzero := cutoff_zero_off_stencil hM hR hD q y hy hx (by rw [dinf_self'' S]; omega)
    change ‖(hWDir S hM hR hD q x : ℂ) • G (H (Dd b U κ f)) x‖ ≤ 0
    rw [hzero, Complex.ofReal_zero, zero_smul, norm_zero]
  apply nrmB_le_of hRhs
  intro x hx
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  swap
  · have hzero : H = 0 := inactive_scalar_cutoff hM hR hD q hq
    have hw : w = 0 := by dsimp only [w]; rw [hzero]; simp
    simpa only [hw, Pi.zero_apply, norm_zero] using hRhs
  by_cases hz : z ∈ ptsB hM hR q
  swap
  · have hzero : H (Dd b U κ f) = 0 := cutoff_Dd_zero hM hR hD U b κ q z hz hf
    have hw : w = 0 := by change H (G (H (Dd b U κ f))) = 0; rw [hzero, map_zero, map_zero]
    simpa only [hw, Pi.zero_apply, norm_zero] using hRhs
  obtain ⟨F, hbond⟩ := hframe q hq
  have he := (scalar_dirichlet_factor_first_sup hM hR hme heM hD U hM₃ hq hC₁ hLip F hbond b κ
    ((mem_ptsB hM hR).1 hy) ((mem_ptsB hM hR).1 hz) hx f hf hA hfA).2
  refine he.trans_eq ?_
  have hScale : Cuw1 S S N δ α C₁ (S.toDomSeq.sc y.1) = Cuw1 S S N δ α C₁ 0 *
      (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by simp [Cuw1]
  rw [hScale]
  ring

omit [NeZero N] in
set_option maxHeartbeats 2100000 in
-- Reverse the concrete product and use the first-factor form of the walk bound.
/-- The positive reversed-walk bound for an output functional with a block
kernel estimate on the first reversed commutator factor. -/
theorem scalar_dirichlet_transpose_positive_of_profiles (U : Config N (SequenceAverages.N0 S))
    (q qn : Cube) (l : List Cube) (y z : Bp S)
    (Φ : Form → ℝ) (hΦ : ∀ (g : Form) (k : ℕ), Φ (((-1 : ℂ) ^ k) • g) = Φ g)
    {ρ ε b c K A Λ : ℝ} (hb : 0 < b) (hε : 0 ≤ ε) (hρ : 0 < ρ - ε)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hΛ : 0 ≤ Λ)
    (hE : ∀ r : Cube, WalksG.FBound (nrmB S) (fun (x p : Bp S) => S.dF x.1 p.1) ρ
      (fun w => scalarDirichletTransposeFactor hM hR hme heM hD U r w) (ptsB hM hR r) (fun _ => b))
    (hFirst : ∀ w : Form, Φ (scalarDirichletTransposeFactor hM hR hme heM hD U qn w) ≤
      K * ∑ p ∈ ptsB hM hR qn, Real.exp (-(ρ * S.dF y.1 p.1)) * nrmB S w p)
    (hsum : ∀ p : Bp S, ∑ w : Bp S, Real.exp (-((ρ - ε) / 2 * S.dF p.1 w.1)) ≤ c)
    (f : Form) (Dω : ℝ)
    (hDω : WalksG.IsLow (ptsB hM hR) (fun (x p : Bp S) => S.dF x.1 p.1) (l.reverse ++ [q]) y z Dω) :
    let H := hCDir (N := N) S hM hR hD q
    let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let μ := (H * G * H) f
    (∀ p, p ∉ ptsB hM hR q → nrmB S μ p = 0) →
    (∀ p ∈ ptsB hM hR q, nrmB S μ p ≤ A * Real.exp (ε * S.dF y.1 p.1) *
      Real.exp (-(ρ * S.dF z.1 p.1)) * Λ) →
    Φ (scalarDirichletWalkT hM hR hme heM hD U q (l ++ [qn]) f) ≤
      (K / b * A) * (b * c) ^ (l.length + 1) * Real.exp (-((ρ - ε) / 2 * Dω)) * Λ := by
  classical
  intro H G μ hμ₀ hμ
  let d (x p : Bp S) := S.dF x.1 p.1
  let E (r : Cube) (w : Form) := scalarDirichletTransposeFactor hM hR hme heM hD U r w
  have hFold := WalksG.walk_bound_phi_last1 (pts := ptsB hM hR) (d := d) (nrm := nrmB S)
    (fun v z => nrmB_nonneg v z) (fun x p => S.dF_nonneg x.1 p.1) (fun p => S.dF_self p.1)
    (fun p w r => S.dF_triangle p.1 w.1 r.1) (fun p w => S.dF_comm p.1 w.1)
    hε hρ Φ E E hK hb.le qn y hFirst hE hsum l.reverse q μ z hA hΛ hμ₀ hμ Dω hDω
  rw [scalar_dirichlet_walk_transpose_apply_with_compression hM hR hme heM hD U, hΦ]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, WalksG.applyE]
  exact hFold.trans_eq (by simp only [List.length_reverse, pow_succ]; field_simp [hb.ne'])

omit [NeZero N] in
private theorem nrmB_walk_sign (y : Bp S) (v : Form) (k : ℕ) :
    nrmB S (((-1 : ℂ) ^ k) • v) y = nrmB S v y := by
  have hEq : (fun x : Fine => ‖(((-1 : ℂ) ^ k) • v) x‖₊) = fun x : Fine => ‖v x‖₊ := by
    funext x
    simp [nnNorm_smul]
  unfold nrmB
  rw [hEq]

set_option maxHeartbeats 3300000 in
-- Both lengths use the differentiated first approximation at the reversed source.
/-- The pointwise source-difference bound of the concrete transposed scalar
walk, including the length-zero term. -/
theorem scalar_dirichlet_transpose_walk_source_sup (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ b : ℝ} (hα : 0 ≤ α) (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|) (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hb : 0 < b) (hbE : bSE S S N (dsf0 S) C₁ C₂ ≤ b)
    (hsum : (S.toContSeq).r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (s : Bool) (κ : Fin 4) (q : Cube) (l : List Cube) (y z : Bp S)
    (f : Form) (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → f x = 0)
    {A : ℝ} (hA : 0 ≤ A) (hfA : ∀ x, ‖f x‖ ≤ A)
    (Dω : ℝ) (hDω : WalksG.IsLow (ptsB hM hR) (fun (x p : Bp S) => S.dF x.1 p.1) (q :: l).reverse.tail y z Dω) :
    let δ := dsf0 S
    let c := (S.toContSeq).c1 (3 / 8) δ
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    nrmB S (scalarDirichletWalkT hM hR hme heM hD U q l (Dd s U κ f)) y ≤
      (Real.sqrt N * Cuw1 S S N δ α C₁ 0 * S.L * (S.L : ℝ) ^ S.toDomSeq.sc y.1) *
        (b * c) ^ l.length * Real.exp (-((7 / 8 * δ - ε) / 2 * Dω)) * A := by
  classical
  intro δ c ε
  let d (x p : Bp S) := S.dF x.1 p.1
  let ρ := 7 / 8 * δ
  let J := Real.sqrt N * Cuw1 S S N δ α C₁ 0
  let Kterm := J * S.L * (S.L : ℝ) ^ S.toDomSeq.sc y.1
  have hδ : 0 < δ := dsf0_pos S
  have hJ : 0 ≤ J := mul_nonneg (Real.sqrt_nonneg _)
    (scalar_walk_first_sup_coeff_nonneg S N 0 hδ.le hα hC₁)
  have hKt : 0 ≤ Kterm := by dsimp only [Kterm]; positivity
  have hε₀ : 0 ≤ ε := div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  have hε₁ : ε ≤ δ / 8 := logL_div_le S hδ ((r1_716_le S hδ).trans hsum)
  have hρε : 0 < ρ - ε := by dsimp only [ρ]; linarith only [hδ, hε₁]
  have hsum' (p : Bp S) : (∑ w : Bp S, Real.exp (-((ρ - ε) / 2 * d p w))) ≤ c := by
    refine (Finset.sum_le_sum fun w _ => Real.exp_le_exp.2 ?_).trans (hsum_inst38 S hsum p)
    change -((7 / 8 * δ - ε) / 2 * d p w) ≤ -(3 / 8 * δ * d p w)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hε₁]) (S.dF_nonneg _ _))
  have hρδ : ρ ≤ δ := by dsimp only [ρ]; linarith only [hδ]
  have hE (r : Cube) : WalksG.FBound (nrmB S) d ρ
      (fun w => scalarDirichletTransposeFactor hM hR hme heM hD U r w) (ptsB hM hR r) (fun _ => b) := by
    intro g w
    have h := scalar_dirichlet_transpose_factor_blocks hM hR hme heM hD U hM₃ hC₁ hLip hC₂ hSecond
      (fun q hq => ⟨(hframe q hq).choose⟩) hb.le hbE r g w
    refine ⟨h.1, fun hw => (h.2 hw).trans ?_⟩
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (nrmB_nonneg _ _)) hb.le
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hρδ (S.dF_nonneg _ _)))
  let H := hCDir (N := N) S hM hR hD q
  let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let μ := (H * G * H) (Dd s U κ f)
  have hterm (w : Bp S) := scalar_dirichlet_transpose_terminal_sup hM hR hme heM hD U hM₃ hα hδ.le hC₁ hLip
    hframe s κ q z f hf hA hfA w
  have hEnd (w : Bp S) (hw : w ∈ ptsB hM hR q) :
      nrmB S μ w ≤ Kterm * Real.exp (ε * d y w) * Real.exp (-(ρ * d z w)) * A := by
    have ha := (pow_sc_le_dF S y.1 w.1).1
    have h := (hterm w).2 hw
    change nrmB S μ w ≤ J * (S.L : ℝ) ^ S.toDomSeq.sc w.1 * Real.exp (-(ρ * d w z)) * A at h
    rw [show d w z = d z w from S.dF_comm w.1 z.1] at h
    exact (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha hJ) (Real.exp_pos _).le) hA)).trans_eq (by dsimp only [Kterm, d]; ring)
  induction l using List.reverseRecOn with
  | nil =>
    change Dω ≤ d y z at hDω
    have hdec : Real.exp (-(ρ * d y z)) ≤ Real.exp (-((ρ - ε) / 2 * Dω)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      exact (mul_le_mul_of_nonneg_left hDω (by positivity : 0 ≤ (ρ - ε) / 2)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hρε, hε₀]) (S.dF_nonneg _ _))
    have hterm' : nrmB S μ y ≤ J * (S.L : ℝ) ^ S.toDomSeq.sc y.1 * Real.exp (-(ρ * d y z)) * A := by
      by_cases hy : y ∈ ptsB hM hR q
      · exact (hterm y).2 hy
      · rw [(hterm y).1 hy]
        positivity
    rw [scalar_dirichlet_walk_transpose_apply_with_compression hM hR hme heM hD U, nrmB_walk_sign]
    simp only [List.reverse_nil, WalksG.applyE, List.length_nil, pow_zero, mul_one]
    change nrmB S μ y ≤ Kterm * Real.exp (-((ρ - ε) / 2 * Dω)) * A
    refine hterm'.trans (mul_le_mul_of_nonneg_right (mul_le_mul ?_ hdec (Real.exp_pos _).le hKt) hA)
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hJ hL) (by positivity)
  | append_singleton l qn _ =>
    have hD' : WalksG.IsLow (ptsB hM hR) d (l.reverse ++ [q]) y z Dω := by
      simpa only [List.reverse_cons, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.cons_append, List.tail_cons, List.append_assoc, List.reverse_nil, List.nil_append] using hDω
    have hFirst (w : Form) : nrmB S (scalarDirichletTransposeFactor hM hR hme heM hD U qn w) y ≤
        b * ∑ p ∈ ptsB hM hR qn, Real.exp (-(ρ * d y p)) * nrmB S w p := by
      by_cases hy : y ∈ ptsB hM hR qn
      · exact (hE qn w y).2 hy
      · rw [(hE qn w y).1 hy]
        exact mul_nonneg hb.le (Finset.sum_nonneg fun p _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _))
    have h := scalar_dirichlet_transpose_positive_of_profiles hM hR hme heM hD U q qn l y z
      (fun w => nrmB S w y) (nrmB_walk_sign y) hb hε₀ hρε hb.le hKt hA hE hFirst hsum' (Dd s U κ f)
      Dω hD' (fun w => (hterm w).1) hEnd
    change _ ≤ Kterm * (b * c) ^ (l ++ [qn]).length * Real.exp (-((ρ - ε) / 2 * Dω)) * A
    simpa only [div_self hb.ne', one_mul, List.length_append, List.length_singleton] using h

/-- Coefficient of the transposed term of length zero in the local Holder norm. -/
noncomputable def scalarTransposeTerminalHolderCoeff (S : SeqDom) (N : ℕ) (δ α β C₁ Z I : ℝ) : ℝ :=
  (1 + 12 * S.L * α) * ((Z + I * Km1 S C₁ + I) * Qc S N δ β) *
    (Real.exp (δ * (S.L + 2)) * (S.L : ℝ) ^ 3 * (16 * S.L * Csc S N) *
      (2 * (S.L : ℝ) ^ 4 * (1 + Km1 S C₁)))

set_option maxHeartbeats 3050000 in
-- The terminal factor uses the source-difference Holder estimate in the clipped frame.
/-- The length-zero transpose with a signed source difference in the local
Holder norm at a retained output block. -/
theorem scalar_dirichlet_transpose_terminal_holder (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|)
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    (hW : WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (b : Bool) (κ : Fin 4)
    {y z : Fine} (hy : y ∈ ptsQt hM hR (q := q)) (hz : z ∈ ptsQ hM hR (q := q))
    (hyD : S.ef y ∈ ΩD) (hSize : 2 * S.L ^ S.toDomSeq.sc y < SequenceAverages.N0 S)
    {β A : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hA : 0 ≤ A)
    (f : Form) (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z) z → f x = 0)
    (hfA : ∀ x, ‖f x‖ ≤ A)
    (ζ : Fine → ℝ) {Z I : ℝ} (hZ : 0 ≤ Z) (hI : 0 ≤ I)
    (hζs : ∀ x, (S.L : ℝ) ^ S.toDomSeq.sc y ≤ (Blocks.dinf x y : ℝ) → ζ x = 0)
    (hζI : ∀ x, |ζ x| ≤ I)
    (hζZ : ∀ x w, (Blocks.d1 x w : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y →
      |ζ x - ζ w| ≤ Z * ((Blocks.d1 x w : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y) ^ β) :
    let H := hCDir (N := N) S hM hR hD q
    let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    Transports.holderNorm S.L (S.toDomSeq.sc y) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • (H * G * H) (Dd b U κ f) x) ≤
      scalarTransposeTerminalHolderCoeff S N δ α β C₁ Z I * (S.L : ℝ) ^ S.toDomSeq.sc y *
        Real.exp (-(δ * S.dF y z)) * A := by
  classical
  intro H G
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let h := hWDir S hM hR hD q
  let V := cfgX (truncD T D F.field)
  let w := SFCov.AdL0 T (fun x => (F.gauge x)⁻¹) f
  let m := mh1 hM hR (q := q) C₁
  let u (x : Fine) := (ζ x : ℂ) • FL T V (Wf T V) D h (Dd b V κ w) x
  have hTL : T.L = S.L := rfl
  have hδ := F.estimate.hδ0.le
  have hh (x : Fine) : |h x| ≤ 1 := by
    obtain ⟨hp, hu⟩ := (toDomainsDirichlet S hM hR hD).pu_mem q (lift S x)
    exact (abs_of_nonneg hp).trans_le hu
  obtain ⟨hyT, hsy⟩ := ptsQt_T hM hR hqt hme heM hM₃ hy
  obtain ⟨hzT, hsz⟩ := ptsQ_T hM hR hqt hme heM hM₃ hz
  change T.toDomSeq.sc y = _ at hsy
  change T.toDomSeq.sc z = _ at hsz
  have hws (x : Fine) (hx : x ∉ Blk T.toDomSeq (T.toDomSeq.sc z) z) : w x = 0 := by
    rw [hsz] at hx
    change Ad (F.gauge x)⁻¹ (f x) = 0
    simp [hf x hx, Ad]
  have hwb (x : Fine) : hs (w x) ≤ A := by
    change hs (Ad (F.gauge x)⁻¹ (f x)) ≤ A
    rw [hs_Ad_unitary (SupportCont.unitary_inv (F.unitary x))]
    exact (hs_le_opNorm (NeZero.pos N) _).trans (hfA x)
  have hm i x := dir_cutoff_first hM hR hD hC₁ hLip q x i
  have hm₀ : 0 ≤ m := (abs_nonneg _).trans (hm 0 y).1
  have hzS (x : Fine) (hx : (T.L : ℝ) ^ T.toDomSeq.sc y ≤ (Blocks.dinf x y : ℝ)) : ζ x = 0 := by
    apply hζs x
    rwa [hsy, hTL] at hx
  have hzM : ∀ x w, (Blocks.d1 x w : ℝ) ≤ (T.L : ℝ) ^ T.toDomSeq.sc y →
      |ζ x - ζ w| ≤ Z * ((Blocks.d1 x w : ℝ) / (T.L : ℝ) ^ T.toDomSeq.sc y) ^ β := by
    rw [hsy, hTL]
    exact hζZ
  have hraw := holder_FD (T := T) F.estimate h hh (m1 := m) hm
    (LipSteps.lip_of_steps h (fun x μ => (hm μ x).1)) b κ (y := y) hzT hA hws hwb hβ₀ hβ₁ ζ hZ hI hzS hζI hzM
  let a := (T.L : ℝ) ^ T.toDomSeq.sc y
  let a' := (T.L : ℝ) ^ T.toDomSeq.sc z
  let Q := QV T N δ β (Z + I * m * a) I (T.toDomSeq.sc y)
  let E := Real.exp (δ * (T.L + 2)) * (T.L : ℝ) ^ 3
  let df := Real.exp (-phiY T δ z y)
  let K := (Z + I * Km1 S C₁ + I) * Qc T N δ β * E * (16 * T.L * Csc T N) *
    (2 * (T.L : ℝ) ^ 4 * (1 + Km1 S C₁))
  have hQ : 0 ≤ Q := QV_nonneg T N hβ₀ hβ₁ (by positivity) hI (T.toDomSeq.sc y)
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hQc : 0 ≤ Qc T N δ β := by
    have ho := QV_nonneg T N (δ := δ) hβ₀ hβ₁ zero_le_one le_rfl (T.toDomSeq.sc y)
    have he := QV_mul T N δ β 1 0 (T.toDomSeq.sc y)
    change QV T N δ β 1 0 (T.toDomSeq.sc y) * a = (1 + 0 : ℝ) * Qc T N δ β at he
    rw [add_zero, one_mul] at he
    rw [← he]
    exact mul_nonneg ho (by dsimp only [a]; positivity)
  have hma : m * a ≤ Km1 S C₁ := by
    dsimp only [a]
    rw [hsy, hTL]
    exact mh1_le hM hR q C₁ (ptsQt_scale hM hR hqt hM₃ hy)
  have hma' : m * a' ≤ Km1 S C₁ := by
    dsimp only [a']
    rw [hsz, hTL]
    exact mh1_le hM hR q C₁ (ptsQ_scale hM hR hqt hM₃ hz).2
  have hKm : 0 ≤ Km1 S C₁ := (mul_nonneg hm₀ (by dsimp only [a]; positivity)).trans hma
  have hK : 0 ≤ K := by dsimp only [K, E]; positivity
  have hQmul : Q * a ≤ (Z + I * Km1 S C₁ + I) * Qc T N δ β := by
    have he : Q * a = (Z + I * m * a + I) * Qc T N δ β := QV_mul T N δ β _ _ (T.toDomSeq.sc y)
    rw [he, mul_assoc I]
    exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hma hI)) le_rfl) hQc
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hya : (q.1 : ℕ) ≤ S.toDomSeq.sc y + 1 :=
    sc_ge_of_near hM hR hqt (x := y) ((ptsQt_mem_walk_cube hM hR hM₃ q hy).trans
      (by have hp := sM_pos (S := S) q.1; linarith))
  have hza := (ptsQ_scale hM hR hqt hM₃ hz).2
  have haScale : a' ^ 2 ≤ (T.L : ℝ) ^ 4 * a ^ 2 := by
    dsimp only [a, a']
    rw [← pow_mul, ← pow_mul, ← pow_add, hsy, hsz]
    exact pow_le_pow_right₀ hL (by omega)
  have hP : Q * E * (df * M0 T (Csc T N) z 0 (2 * A)) +
      Q * E * (df * M0 T (Csc T N) z (m * (2 * A)) 0) ≤ K * a * df * A := by
    have he : Q * E * (df * M0 T (Csc T N) z 0 (2 * A)) +
        Q * E * (df * M0 T (Csc T N) z (m * (2 * A)) 0) =
        Q * E * (16 * T.L * Csc T N) * (2 * (a' ^ 2 * (1 + m * a'))) * df * A := by
      unfold M0
      dsimp only [a']
      rw [show 3 * T.toDomSeq.sc z = 2 * T.toDomSeq.sc z + T.toDomSeq.sc z by ring, pow_add,
        ← pow_mul, mul_comm (T.toDomSeq.sc z) 2]
      ring
    rw [he]
    calc
      _ ≤ Q * E * (16 * T.L * Csc T N) * (2 * (((T.L : ℝ) ^ 4 * a ^ 2) * (1 + Km1 S C₁))) * df * A := by
        have hk : 1 + m * a' ≤ 1 + Km1 S C₁ := add_le_add le_rfl hma'
        gcongr
      _ = (Q * a) * (E * (16 * T.L * Csc T N) * (2 * (T.L : ℝ) ^ 4 * (1 + Km1 S C₁))) *
          a * df * A := by ring
      _ ≤ ((Z + I * Km1 S C₁ + I) * Qc T N δ β) *
          (E * (16 * T.L * Csc T N) * (2 * (T.L : ℝ) ^ 4 * (1 + Km1 S C₁))) * a * df * A := by
        have hh : 0 ≤ E * (16 * T.L * Csc T N) * (2 * (T.L : ℝ) ^ 4 * (1 + Km1 S C₁)) := by
          dsimp only [E]
          positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQmul hh) (by dsimp only [a]; positivity))
          (Real.exp_pos _).le) hA
      _ = _ := by dsimp only [K]; ring
  have hd : df ≤ Real.exp (-(δ * S.dF y z)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
      (dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y z) hδ))
  have hb : Transports.holderNorm T.L (T.toDomSeq.sc y) SmallPlaquettes.triv β (fun (_ : Unit) => u) ≤
      K * a * Real.exp (-(δ * S.dF y z)) * A := by
    have hr : Transports.holderNorm T.L (T.toDomSeq.sc y) SmallPlaquettes.triv β (fun (_ : Unit) => u) ≤
        Q * E * (df * M0 T (Csc T N) z 0 (2 * A)) + Q * E * (df * M0 T (Csc T N) z (m * (2 * A)) 0) :=
      hraw.trans_eq (by dsimp only [Q, E, a, df]; ring)
    exact (hr.trans hP).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by dsimp only [a]; positivity)) hA)
  let yT : Bp T := ⟨y, hyT⟩
  have hyRet : yT.1 ∈ D := by
    change y ∈ scalarCubeDir (S := S) hM hR hme heM hD q
    simp only [scalarCubeDir, dite_eq_left hq, Set.mem_inter_iff]
    refine ⟨hyD, ptsQt_cubeD hM hR hqt hme heM hM₃ hy ?_⟩
    rw [dinf_self'' S, Nat.cast_zero]
    positivity
  have hSizeT : 2 * T.L ^ T.toDomSeq.sc yT.1 < SequenceAverages.N0 T := by
    change 2 * T.L ^ T.toDomSeq.sc y < SequenceAverages.N0 S
    rwa [hsy, hTL]
  have hAct := clipped_scalar_output_holder_from_frame (T := T) D hW U F hbond yT hyRet hSizeT
    hβ₀.le hβ₁.le u (fun x hx => by
      change (ζ x : ℂ) • _ = 0
      rw [hzS x (by exact_mod_cast hx), Complex.ofReal_zero, zero_smul]) hb
  have hG : H * G * H = FL T U (Wf T U) D h := by
    have he : G = Gp' T.toDomSeq U (Wf T U) D := by simp only [G, scalarCubeOp, dite_eq_left hq]; rfl
    rw [he]
    rfl
  have hEq : FL T U (Wf T U) D h (Dd b U κ f) =
      SFCov.AdL0 T F.gauge (FL T V (Wf T V) D h (Dd b V κ w)) := by
    refine (FL_gauge (T := T) D U V F.gauge F.inverse_cov h (Dd b U κ f)).trans ?_
    exact congrArg (fun v => SFCov.AdL0 T F.gauge (hmul h v))
      (clipped_scalar_source_in_frame (T := T) D U F hbond h b κ f)
  have he : (fun (_ : Unit) x => (ζ x : ℂ) • (H * G * H) (Dd b U κ f) x) =
      (fun (_ : Unit) x => Ad (F.gauge x) (u x)) := by
    funext i x
    have hh : (H * G * H) (Dd b U κ f) = SFCov.AdL0 T F.gauge (FL T V (Wf T V) D h (Dd b V κ w)) :=
      (LinearMap.congr_fun hG (Dd b U κ f)).trans hEq
    exact (congrArg (fun v : Form => (ζ x : ℂ) • v x) hh).trans (Ad_smul _ _ _).symm
  rw [he]
  change Transports.holderNorm T.L (T.toDomSeq.sc y) U β (fun (_ : Unit) x => Ad (F.gauge x) (u x)) ≤ _ at hAct
  rw [hsy, hTL] at hAct
  refine hAct.trans_eq ?_
  dsimp only [K, E, a, scalarTransposeTerminalHolderCoeff, Qc]
  rw [hsy, hTL, show Csc T N = Csc S N from rfl,
    show C2 T δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) = C2 S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) from rfl,
    show CTh T δ (Csc S N) = CTh S δ (Csc S N) from rfl]
  ring

omit [NeZero N] in
private theorem holder_walk_sign (U : Config N (SequenceAverages.N0 S)) (y : Bp S)
    (β : ℝ) (ζ : Fine → ℝ) (v : Form) (k : ℕ) :
    Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • (((-1 : ℂ) ^ k) • v) x) =
    Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • v x) := by
  let c := (-1 : ℂ) ^ k
  let w (x : Fine) := (ζ x : ℂ) • v x
  have he : (fun (_ : Unit) x => (ζ x : ℂ) • (c • v) x) = fun (_ : Unit) x => c • w x := by
    funext i x
    change (ζ x : ℂ) • (c • v x) = c • ((ζ x : ℂ) • v x)
    exact smul_comm (ζ x : ℂ) c (v x)
  rw [he]
  have hc : ‖c‖ = 1 := by simp [c, norm_pow]
  have hδ (W : Matˣ) (x z : Fine) : ‖Ad W (c • w z) - c • w x‖ = ‖Ad W (w z) - w x‖ := by
    rw [Ad_smul, ← smul_sub, norm_smul, hc, one_mul]
  refine le_antisymm ((Transports.holderNorm_le_iff Transports.holderNorm_nonneg).2 ?_)
    ((Transports.holderNorm_le_iff Transports.holderNorm_nonneg).2 ?_)
  · intro i x z path hne hd hp
    rw [hδ]
    exact Transports.le_holderNorm (f := fun (_ : Unit) => w) i hne hd hp
  · intro i x z path hne hd hp
    rw [← hδ]
    exact Transports.le_holderNorm (f := fun (_ : Unit) x => c • w x) i hne hd hp

set_option maxHeartbeats 3100000 in
-- The first reversed factor supplies the output regularity and the last
-- supplies the differentiated source.
/-- The source-difference Holder bound for a positive reversed walk length. -/
theorem scalar_dirichlet_transpose_positive_holder (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ b : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|) (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    {qn : Cube} (hqn : (toDomainsDirichlet S hM hR hD).InD qn)
    (hW : WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hqn) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD qn))
    (hb : 0 < b) (hbE : bSE S S N (dsf0 S) C₁ C₂ ≤ b)
    (hsum : (S.toContSeq).r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (s : Bool) (κ : Fin 4) (q : Cube) (l : List Cube) (y z : Bp S)
    (hy : y.1 ∈ ptsQt hM hR (q := qn)) (hyD : S.ef y.1 ∈ ΩD)
    (hSize : 2 * S.L ^ S.toDomSeq.sc y.1 < SequenceAverages.N0 S)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (ζ : Fine → ℝ) {Z I : ℝ} (hZ : 0 ≤ Z) (hI : 0 ≤ I)
    (hζs : ∀ x, (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (Blocks.dinf x y.1 : ℝ) → ζ x = 0)
    (hζI : ∀ x, |ζ x| ≤ I)
    (hζZ : ∀ x w, (Blocks.d1 x w : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1 →
      |ζ x - ζ w| ≤ Z * ((Blocks.d1 x w : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ β)
    (f : Form) (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → f x = 0)
    {A : ℝ} (hA : 0 ≤ A) (hfA : ∀ x, ‖f x‖ ≤ A)
    (Dω : ℝ) (hDω : WalksG.IsLow (ptsB hM hR) (fun (x p : Bp S) => S.dF x.1 p.1) (l.reverse ++ [q]) y z Dω) :
    let δ := dsf0 S
    let c := (S.toContSeq).c1 (3 / 8) δ
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let K := max 0 ((1 + 12 * S.L * α) * ((Z + I * Km1 S C₁ + I) * Qc S N δ β * PE S S N δ C₁ C₂))
    Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • scalarDirichletWalkT hM hR hme heM hD U q (l ++ [qn]) (Dd s U κ f) x) ≤
      (K / b * (Real.sqrt N * Cuw1 S S N δ α C₁ 0) * S.L * (S.L : ℝ) ^ S.toDomSeq.sc y.1) *
        (b * c) ^ (l.length + 1) * Real.exp (-((7 / 8 * δ - ε) / 2 * Dω)) * A := by
  classical
  intro δ c ε K
  obtain ⟨F, hbond⟩ := hframe qn hqn
  let d (x p : Bp S) := S.dF x.1 p.1
  let ρ := 7 / 8 * δ
  let E (r : Cube) (w : Form) := scalarDirichletTransposeFactor hM hR hme heM hD U r w
  let H := hCDir (N := N) S hM hR hD q
  let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)
  let μ := (H * G * H) (Dd s U κ f)
  let Φ (g : Form) := Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • g x)
  let J := Real.sqrt N * Cuw1 S S N δ α C₁ 0
  let Aterm := J * S.L * (S.L : ℝ) ^ S.toDomSeq.sc y.1
  have hα := F.estimate.hα0
  have hδ : 0 < δ := dsf0_pos S
  have hJ : 0 ≤ J := mul_nonneg (Real.sqrt_nonneg _)
    (scalar_walk_first_sup_coeff_nonneg S N 0 hδ.le hα hC₁)
  have hAterm : 0 ≤ Aterm := by dsimp only [Aterm]; positivity
  have hK : 0 ≤ K := le_max_left _ _
  have hε₀ : 0 ≤ ε := div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  have hε₁ : ε ≤ δ / 8 := logL_div_le S hδ ((r1_716_le S hδ).trans hsum)
  have hρε : 0 < ρ - ε := by dsimp only [ρ]; linarith only [hδ, hε₁]
  have hρδ : ρ ≤ δ := by dsimp only [ρ]; linarith only [hδ]
  have hsum' (p : Bp S) : (∑ w : Bp S, Real.exp (-((ρ - ε) / 2 * d p w))) ≤ c := by
    refine (Finset.sum_le_sum fun w _ => Real.exp_le_exp.2 ?_).trans (hsum_inst38 S hsum p)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by dsimp only [ρ]; linarith only [hε₁]) (S.dF_nonneg _ _))
  have hE (r : Cube) : WalksG.FBound (nrmB S) d ρ (E r) (ptsB hM hR r) (fun _ => b) := by
    intro g w
    have h := scalar_dirichlet_transpose_factor_blocks hM hR hme heM hD U hM₃ hC₁ hLip hC₂ hSecond
      (fun r hr => ⟨(hframe r hr).choose⟩) hb.le hbE r g w
    refine ⟨h.1, fun hw => (h.2 hw).trans ?_⟩
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (nrmB_nonneg _ _)) hb.le
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hρδ (S.dF_nonneg _ _)))
  have hFirst (g : Form) : Φ (E qn g) ≤ K * ∑ p ∈ ptsB hM hR qn, Real.exp (-(ρ * d y p)) * nrmB S g p := by
    have h := scalar_dirichlet_transpose_factor_holder_blocks hM hR hme heM hD U hM₃ hqn
      hC₁ hLip hC₂ hSecond F hW hbond y hy hyD hSize hβ₀ hβ₁ g ζ hZ hI hζs hζI hζZ
    refine h.trans ((mul_le_mul_of_nonneg_right (le_max_right 0 _)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _))).trans ?_)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (nrmB_nonneg _ _)) hK
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hρδ (S.dF_nonneg _ _)))
  have hterm (w : Bp S) := scalar_dirichlet_transpose_terminal_sup hM hR hme heM hD U hM₃ hα hδ.le hC₁ hLip
    hframe s κ q z f hf hA hfA w
  have hEnd (w : Bp S) (hw : w ∈ ptsB hM hR q) :
      nrmB S μ w ≤ Aterm * Real.exp (ε * d y w) * Real.exp (-(ρ * d z w)) * A := by
    have ha := (pow_sc_le_dF S y.1 w.1).1
    have h := (hterm w).2 hw
    change nrmB S μ w ≤ J * (S.L : ℝ) ^ S.toDomSeq.sc w.1 * Real.exp (-(ρ * d w z)) * A at h
    rw [show d w z = d z w from S.dF_comm w.1 z.1] at h
    exact (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha hJ) (Real.exp_pos _).le) hA)).trans_eq (by dsimp only [Aterm, d]; ring)
  have hu := scalar_dirichlet_transpose_positive_of_profiles hM hR hme heM hD U q qn l y z Φ
    (holder_walk_sign U y β ζ) hb hε₀ hρε hK hAterm hA hE hFirst hsum' (Dd s U κ f)
    Dω hDω (fun w => (hterm w).1) hEnd
  exact hu.trans_eq (by dsimp only [Aterm, J, ρ]; ring)

omit [NeZero N] in
set_option maxHeartbeats 1800000 in
-- The first factor of the reversed walk is the last cube of the original walk.
/-- A reversed term vanishes wherever its output cutoff vanishes or the site
is outside the retained domain. -/
theorem scalar_dirichlet_transpose_zero_of_output (U : Config N (SequenceAverages.N0 S))
    (q : Cube) (l : List Cube) (f : Form) (x : Fine)
    (hx : hWDir S hM hR hD (WalksG.lastCube q l) x = 0 ∨ S.ef x ∉ ΩD) :
    scalarDirichletWalkT hM hR hme heM hD U q l f x = 0 := by
  classical
  let H := hCDir (N := N) S hM hR hD
  let G := fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
    (scalarCubeOp hM hR hme heM hD U r)
  let Δ := DeltaS S.toDomSeq U (Wf S U)
  let P : Module.End ℂ Form := piD (S.ef ⁻¹' ΩD)
  have hcut (r : Cube) (v : Form) (h : hWDir S hM hR hD r x = 0 ∨ S.ef x ∉ ΩD) :
      H r (G r v) x = 0 := by
    change (hWDir S hM hR hD r x : ℂ) • G r v x = 0
    rcases h with h | h
    · rw [h, Complex.ofReal_zero, zero_smul]
    · have hx' : x ∉ scalarCubeDir (S := S) hM hR hme heM hD r :=
        fun hr => h (scalarCubeDir_subset hM hR hme heM hD r hr)
      have hG : G r v x = 0 := by
        let D := scalarCubeDir (S := S) hM hR hme heM hD r
        change piD D (Ring.inverse (ckern (piD D) (scalarCubeOp hM hR hme heM hD U r)) v) x = 0
        rw [piD_apply, ite_eq_right hx']
      rw [hG, smul_zero]
  rw [scalar_dirichlet_walk_transpose_apply_with_compression hM hR hme heM hD U]
  change ((-1 : ℂ) ^ l.length) • WalksG.applyE
    (fun r w => scalarDirichletTransposeFactor hM hR hme heM hD U r w) l.reverse ((H q * G q * H q) f) x = 0
  induction l using List.reverseRecOn with
  | nil =>
    rw [List.reverse_nil, WalksG.applyE]
    change _ • H q (G q (H q f)) x = 0
    rw [hcut q (H q f) hx, smul_zero]
  | append_singleton l r _ =>
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, WalksG.applyE]
    change _ • H r (G r (WalksG.Kp Δ (H r) (P _))) x = 0
    have hqr : WalksG.lastCube q (l ++ [r]) = r := WalksG.lastCube_append r q l
    rw [hqr] at hx
    rw [hcut r _ hx, smul_zero]

end CoreLean.WalkLocal
