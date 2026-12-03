import CoreLean.WalkDirichletScalarComparison
import CoreLean.WalkChainPow

/-! The squared scalar Green operators used in the block remainder. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A bound for one input block gives a kernel bound for general inputs
by decomposing the input over the determining blocks. -/
theorem scalar_kernel_of_block_values_order (S : SeqDom) (p : ℕ)
    (F : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) {B ρ : ℝ} (hB : 0 ≤ B)
    (hval : ∀ (y' : Bp S) (g : Site (SequenceAverages.N0 S) → Mat) {m : ℝ},
      0 ≤ m → (∀ x, ‖g x‖ ≤ m) → (∀ x, bc S.toDomSeq x ≠ y'.1 → g x = 0) →
      ∀ x, ‖F g x‖ ≤ B * (S.L : ℝ) ^ (p * S.toDomSeq.sc x) *
        (m * Real.exp (-(ρ * S.dF (bc S.toDomSeq x) y'.1))))
    (f : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) :
    nrmB S (F f) y ≤ B * (S.L : ℝ) ^ (p * S.toDomSeq.sc y.1) *
      ∑ y' : Bp S, Real.exp (-(ρ * S.dF y.1 y'.1)) * nrmB S f y' := by
  classical
  let g (y' : Bp S) (x : Site (SequenceAverages.N0 S)) :=
    if bc S.toDomSeq x = y'.1 then f x else 0
  have hf : f = ∑ y' : Bp S, g y' := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem
      (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) (Finset.mem_univ _) (fun b _ hb => by
        have he : bc S.toDomSeq x ≠ b.1 := fun h => hb (Subtype.ext h.symm)
        simp [g, he])]
    simp [g]
  have hnorm (y' : Bp S) (x : Site (SequenceAverages.N0 S)) : ‖g y' x‖ ≤ nrmB S f y' := by
    by_cases hx : bc S.toDomSeq x = y'.1
    · have hx' : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1 := by
        rw [← hx]
        exact mem_blk_bc S x
      simpa only [g, ite_eq_left hx] using norm_le_nrmB f y' hx'
    · simpa only [g, ite_eq_right hx, norm_zero] using nrmB_nonneg f y'
  refine nrmB_le_of (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg f y')))
    fun x hx => ?_
  conv_lhs => rw [hf, map_sum, Finset.sum_apply]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y' _ => ?_)
  have hbc := bc_of_mem_blk S.toDomSeq y.2 hx
  have hsc := sc_of_mem_blk S y.2 hx
  have hv := hval y' (g y') (nrmB_nonneg f y') (hnorm y') (fun z hz => by simp [g, hz]) x
  rw [hbc, hsc] at hv
  exact hv.trans (le_of_eq (by ring))

/-- A bound for one input block gives a kernel bound for general inputs
by decomposing the input over the determining blocks. -/
theorem scalar_kernel_of_block_values (S : SeqDom)
    (F : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) {B ρ : ℝ} (hB : 0 ≤ B)
    (hval : ∀ (y' : Bp S) (g : Site (SequenceAverages.N0 S) → Mat) {m : ℝ},
      0 ≤ m → (∀ x, ‖g x‖ ≤ m) → (∀ x, bc S.toDomSeq x ≠ y'.1 → g x = 0) →
      ∀ x, ‖F g x‖ ≤ B * (S.L : ℝ) ^ (2 * S.toDomSeq.sc x) *
        (m * Real.exp (-(ρ * S.dF (bc S.toDomSeq x) y'.1))))
    (f : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) :
    nrmB S (F f) y ≤ B * (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1) *
      ∑ y' : Bp S, Real.exp (-(ρ * S.dF y.1 y'.1)) * nrmB S f y' :=
  scalar_kernel_of_block_values_order S 2 F hB hval f y

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- The squared Green difference on the clipped domain splits into two
compositions with the scalar Green difference. The local Green operator
preserves the projected input space. -/
theorem block_green_clip_square_identity {T : SeqDom}
    (U : Config N (SequenceAverages.N0 T)) (D : Set (Site (SequenceAverages.N0 T)))
    (F : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat)) :
    let Q := piF0 hG D
    let Fl := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    F * F * Q - Fl * Fl = F * (F * Q - Fl) + (F * Q - Fl) * Fl := by
  dsimp only
  let Q := piF0 hG D
  let Fl := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  have hQ : Q * Fl = Fl := LinearMap.ext fun f =>
    (Gp_supp T hG U 1 D (fun _ => True) (fun W => LogM (W : Mat)) f).1
  change F * F * Q - Fl * Fl = F * (F * Q - Fl) + (F * Q - Fl) * Fl
  rw [mul_sub, sub_mul, mul_assoc F F Q, mul_assoc F Q Fl, hQ]
  abel

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat

set_option maxHeartbeats 2400000 in
-- The kernel bound instantiates the weighted series for each source block.
/-- The physical Dirichlet Green operator has an exponentially decaying
block kernel with the squared spacing at its output. -/
theorem block_scalar_green_kernel (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hcomm : ∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f))
    (f : Form) (y : Bp S) :
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    let B := (SequenceAverages.a0 S ^ 2 * Real.sqrt N) *
      (48 * max 0 (scalarValueCoeff S N (dsf0 S)) * c / (1 - r))
    nrmB S (F f) y ≤ B * (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1) *
      ∑ z : Bp S, Real.exp (-(7 / 16 * dsf0 S * S.dF y.1 z.1)) * nrmB S f z := by
  dsimp only
  let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
  let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
  let k := Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM
  let r := 48 * max 0 k * c
  let B := (SequenceAverages.a0 S ^ 2 * Real.sqrt N) *
    (48 * max 0 (scalarValueCoeff S N (dsf0 S)) * c / (1 - r))
  let ρ := 7 / 16 * dsf0 S
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum_inst S hsum y)
  have hr : r < 1 := by
    by_cases hk : 0 ≤ k
    · simpa only [r, max_eq_right hk] using hsmall
    · simp [r, max_eq_left (le_of_not_ge hk)]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  change nrmB S (F f) y ≤ B * (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1) *
    ∑ z : Bp S, Real.exp (-(ρ * S.dF y.1 z.1)) * nrmB S f z
  refine scalar_kernel_of_block_values S F hB ?_ f y
  intro z g m hm hgm hgs x
  have hprof (t : Fine) : ‖g t‖ ≤ m * Real.exp (-(ρ * S.dF (bc S.toDomSeq t) z.1)) := by
    by_cases ht : bc S.toDomSeq t = z.1
    · simpa only [ht, S.dF_self, mul_zero, neg_zero, Real.exp_zero, mul_one] using hgm t
    · rw [hgs t ht, norm_zero]
      positivity
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; have := (dsf0_pos S).le; positivity
  have hv := (block_scalar_green_profile hM hR hme heM hD hG U hM3 hC10 hC1 hC20 hC2
    hsum hframe hK hsmall hcomm hρ (le_refl ρ) z.1 g hm hprof x).2
  refine hv.trans (le_of_eq ?_)
  dsimp only [B, c, r, k]
  ring

set_option maxHeartbeats 2600000 in
-- The pointwise differentiated profile is summed over the determining input blocks.
/-- The forward derivative of the retained scalar Green operator has
an exponentially decaying kernel with one spacing factor at the output. -/
theorem block_scalar_green_gradient_kernel (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f))
    (κ : Fin 4) (f : Form) (y : Bp S) :
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    let B := (SequenceAverages.a0 S ^ 2 * Real.sqrt N) *
      (48 * scalarFirstGradientCoeff S N α (dsf0 S) C1 * c / (1 - r))
    nrmB S (Dfw 1 U κ (F f)) y ≤ B * (S.L : ℝ) ^ S.toDomSeq.sc y.1 *
      ∑ z : Bp S, Real.exp (-(7 / 16 * dsf0 S * S.dF y.1 z.1)) * nrmB S f z := by
  dsimp only
  let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
  let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
  let k := Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM
  let r := 48 * max 0 k * c
  let B := (SequenceAverages.a0 S ^ 2 * Real.sqrt N) *
    (48 * scalarFirstGradientCoeff S N α (dsf0 S) C1 * c / (1 - r))
  let ρ := 7 / 16 * dsf0 S
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum_inst S hsum y)
  have hr : r < 1 := by
    by_cases hk : 0 ≤ k
    · simpa only [r, max_eq_right hk] using hsmall
    · simp [r, max_eq_left (le_of_not_ge hk)]
  have hB₀ := scalarFirstGradientCoeff_nonneg S N α (dsf0 S) C1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  change nrmB S (Dfw 1 U κ (F f)) y ≤ B * (S.L : ℝ) ^ S.toDomSeq.sc y.1 *
    ∑ z : Bp S, Real.exp (-(ρ * S.dF y.1 z.1)) * nrmB S f z
  let A : Module.End ℂ Form := DfwL S U κ * F
  have hA (w : Form) : A w = Dfw 1 U κ (F w) :=
    funext fun x => DfwL_apply S U κ (F w) x
  rw [← hA]
  refine (scalar_kernel_of_block_values_order S 1 A hB ?_ f y).trans_eq (by rw [one_mul])
  intro z g m hm hgm hgs x
  have hprof (t : Fine) : ‖g t‖ ≤ m * Real.exp (-(ρ * S.dF (bc S.toDomSeq t) z.1)) := by
    by_cases ht : bc S.toDomSeq t = z.1
    · simpa only [ht, S.dF_self, mul_zero, neg_zero, Real.exp_zero, mul_one] using hgm t
    · rw [hgs t ht, norm_zero]
      positivity
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; have := (dsf0_pos S).le; positivity
  have hv := (block_scalar_green_gradient_profile hM hR hme heM hD hG U hM3 hC10 hC1 hC20
    hC2 hsum hframe hK hsmall hU hcomm hρ (le_refl ρ) z.1 g hm hprof κ x).2
  rw [hA, one_mul]
  refine hv.trans (le_of_eq ?_)
  dsimp only [B, c, r, k]
  ring

/-- Two applications of a clipped scalar Green operator preserve a local
exponential profile, with a square of the largest local spacing. -/
theorem clipped_block_green_square_profile (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T)) (D : Set (Site (SequenceAverages.N0 T)))
    {α δ c : ℝ} (frame : ClippedScalarFrame T D U α δ)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
      DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hK : IsUnit (ckern (piD D) (DeltaS T.toDomSeq U (Wf T U))))
    (hδ : 0 ≤ δ) (j : ℕ) (hsc : ∀ x, T.toDomSeq.sc x ≤ j)
    (hsum : ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(7 / 16 * δ * T.dF y.1 z.1)) ≤ c)
    (y₀ : Bp T) (f : Site (SequenceAverages.N0 T) → Mat) {m : ℝ} (hm : 0 ≤ m)
    (hf : ∀ x, ‖f x‖ ≤ m) (hsupp : ∀ x, bc T.toDomSeq x ≠ y₀.1 → f x = 0)
    (x : Site (SequenceAverages.N0 T)) :
    let Fl := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let B := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N δ)
    ‖Fl (Fl f) x‖ ≤ (T.L : ℝ) ^ (2 * T.toDomSeq.sc x) *
      ((B ^ 2 * (T.L : ℝ) ^ (2 * j) * c * m) *
        Real.exp (-(7 / 16 * δ * T.dF (bc T.toDomSeq x) y₀.1))) := by
  dsimp only
  let Fl := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let B := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N δ)
  let a (z : Site (SequenceAverages.N0 T)) := (T.L : ℝ) ^ (2 * T.toDomSeq.sc z)
  let amax := (T.L : ℝ) ^ (2 * j)
  let η := 7 / 16 * δ
  let y : Bp T := ⟨bc T.toDomSeq x, bc_mem_detB T x⟩
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have ha (z) : a z ≤ amax := by
    dsimp only [a, amax]
    have hL : (1 : ℝ) ≤ (T.L : ℝ) := by exact_mod_cast T.Lpos
    exact pow_le_pow_right₀ hL (Nat.mul_le_mul_left _ (hsc z))
  have hval (z : Bp T) (g : Site (SequenceAverages.N0 T) → Mat) {b : ℝ} (hb : 0 ≤ b)
      (hg : ∀ u, ‖g u‖ ≤ b) (hgs : ∀ u, bc T.toDomSeq u ≠ z.1 → g u = 0)
      (u : Site (SequenceAverages.N0 T)) :
      ‖Fl g u‖ ≤ B * a u * (b * Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq u) z.1))) := by
    refine (clipped_block_green_values T D hG U frame hcomm hK z.1 z.2 g hb hg hgs u).trans ?_
    dsimp only [B, a]
    calc
      _ ≤ (SequenceAverages.a0 T ^ 2 * Real.sqrt N) *
          ((max 0 (scalarValueCoeff T N δ) * (T.L : ℝ) ^ (2 * T.toDomSeq.sc u)) *
            (b * Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq u) z.1)))) := by
        gcongr
        exact le_max_right _ _
      _ = _ := by ring
  have hin (z : Bp T) : nrmB T (Fl f) z ≤
      B * amax * (m * Real.exp (-(7 / 8 * δ * T.dF z.1 y₀.1))) := by
    refine nrmB_le_of (by dsimp only [amax]; positivity) fun u hu => ?_
    have hv := hval y₀ f hm hf hsupp u
    rw [bc_of_mem_blk T.toDomSeq z.2 hu] at hv
    exact hv.trans (by gcongr; exact ha u)
  let p := B * amax * (m * Real.exp (-(η * T.dF y.1 y₀.1)))
  have hp : 0 ≤ p := by dsimp only [p, amax]; positivity
  have hterm (z : Bp T) :
      Real.exp (-(7 / 8 * δ * T.dF y.1 z.1)) * nrmB T (Fl f) z ≤
        p * Real.exp (-(η * T.dF y.1 z.1)) := by
    have hexp : Real.exp (-(7 / 8 * δ * T.dF y.1 z.1)) *
        Real.exp (-(7 / 8 * δ * T.dF z.1 y₀.1)) ≤
          Real.exp (-(η * T.dF y.1 y₀.1)) * Real.exp (-(η * T.dF y.1 z.1)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      dsimp only [η]
      nlinarith only [mul_le_mul_of_nonneg_left (T.dF_triangle y.1 z.1 y₀.1) hδ,
        mul_nonneg hδ (T.dF_nonneg z.1 y₀.1)]
    calc
      _ ≤ Real.exp (-(7 / 8 * δ * T.dF y.1 z.1)) *
          (B * amax * (m * Real.exp (-(7 / 8 * δ * T.dF z.1 y₀.1)))) :=
        mul_le_mul_of_nonneg_left (hin z) (Real.exp_pos _).le
      _ = (B * amax * m) * (Real.exp (-(7 / 8 * δ * T.dF y.1 z.1)) *
          Real.exp (-(7 / 8 * δ * T.dF z.1 y₀.1))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hexp (by dsimp only [amax]; positivity)).trans
        (le_of_eq (by dsimp only [p]; ring))
  have houter := scalar_kernel_of_block_values T Fl hB hval (Fl f) y
  change ‖Fl (Fl f) x‖ ≤ a x *
    ((B ^ 2 * amax * c * m) * Real.exp (-(η * T.dF y.1 y₀.1)))
  have haeq : a y.1 = a x := congrArg (fun i => (T.L : ℝ) ^ (2 * i)) (sc_bc T.toDomSeq x)
  calc
    _ ≤ nrmB T (Fl (Fl f)) y := norm_le_nrmB _ y (mem_blk_bc T x)
    _ ≤ B * a x * ∑ z : Bp T, Real.exp (-(7 / 8 * δ * T.dF y.1 z.1)) * nrmB T (Fl f) z := by
      rw [← haeq]
      exact houter
    _ ≤ B * a x * (p * c) := by
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [a]; positivity)
      calc
        _ ≤ ∑ z : Bp T, p * Real.exp (-(η * T.dF y.1 z.1)) := Finset.sum_le_sum fun z _ => hterm z
        _ = p * ∑ z : Bp T, Real.exp (-(η * T.dF y.1 z.1)) := by rw [Finset.mul_sum]
        _ ≤ p * c := mul_le_mul_of_nonneg_left (hsum y) hp
    _ = _ := by dsimp only [p]; ring

set_option maxHeartbeats 5200000 in
-- Both terms use the exact compressed scalar Green operators.
/-- The squared scalar Green difference on a single retained source block
has exponential smallness in the large-block size. The two scale factors
come from the global and local Green compositions, respectively. -/
theorem block_green_clip_square_quantitative (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hcomm : ∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hε : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 7 / 32 * dsf0 S)
    (hsumS : (S.toContSeq).r1 (7 / 64) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsumT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      (T.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (y₀ : Fine)
    (hy₀ : y₀ ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq)
    (hy : dist (S.ef y₀) (cubeC (S := S) hM hR (q := q)) ≤ 2 * sM S q.1)
    (f : Form) (hsrc : piF0 hG (scalarCubeDir (S := S) hM hR hme heM hD q) f = f)
    {m : ℝ} (hm : 0 ≤ m) (hf : ∀ z, ‖f z‖ ≤ m)
    (hsupp : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ z : Fine, bc T.toDomSeq z ≠ y₀ → f z = 0)
    (x : Fine) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
    let Fl := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    let δ := dsf0 S
    let ρ := 7 / 16 * δ
    let σ := 7 / 32 * δ
    let τ := 7 / 64 * δ
    let ℓ := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2
    let c := (S.toContSeq).c1 (7 / 16) δ
    let r := 48 * max 0 (Cw S N δ α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    let B := (SequenceAverages.a0 S ^ 2 * Real.sqrt N) *
      (48 * max 0 (scalarValueCoeff S N δ) * c / (1 - r))
    let Bl := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N δ)
    let K := B * ((SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * Real.exp (6 * ρ))
    let a := (S.L : ℝ) ^ (2 * S.toDomSeq.sc x)
    ‖F (F f) x - Fl (Fl f) x‖ ≤
      (B * a ^ 2 * (K * Bl * (S.L : ℝ) ^ 2 * (S.toContSeq).c1 (7 / 64) δ) +
        a * (K * Bl ^ 2 * (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) * (T.toContSeq).c1 (7 / 16) δ)) *
      (m * (Real.exp (-(σ * ℓ)) * Real.exp (-(τ * S.dF (bc S.toDomSeq x) y₀)))) := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let C : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let Q : Module.End ℂ Form := piF0 hG C
  let F : Module.End ℂ Form := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
  let Fl : Module.End ℂ Form := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
  let δ := dsf0 S
  let ρ := 7 / 16 * δ
  let σ := 7 / 32 * δ
  let τ := 7 / 64 * δ
  let ℓ := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2
  let c := (S.toContSeq).c1 (7 / 16) δ
  let r := 48 * max 0 (Cw S N δ α C1 C2 / (S.L : ℝ) ^ S.mM) * c
  let B := (SequenceAverages.a0 S ^ 2 * Real.sqrt N) *
    (48 * max 0 (scalarValueCoeff S N δ) * c / (1 - r))
  let Bl := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N δ)
  let K := B * ((SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * Real.exp (6 * ρ))
  let a (z : Fine) := (S.L : ℝ) ^ (2 * S.toDomSeq.sc z)
  let cT := (T.toContSeq).c1 (7 / 16) δ
  let cS := (S.toContSeq).c1 (7 / 64) δ
  let j : ℕ := (q.1 : ℕ) + 1
  let J := (S.L : ℝ) ^ (2 * j)
  let E := Real.exp (-(σ * ℓ))
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let frame := (hframe q hq).some
  have hKT : IsUnit (ckern (piD C) (DeltaS T.toDomSeq U (Wf T U))) := by
    have hop : scalarCubeOp hM hR hme heM hD U q =
        (show Module.End ℂ Form from DeltaS T.toDomSeq U (Wf T U)) := by
      simp only [scalarCubeOp, dite_eq_left hq]
      rfl
    have hk := hK q hq
    rw [hop] at hk
    exact hk
  have hδ : 0 < δ := dsf0_pos S
  have hBl : 0 ≤ Bl := by dsimp only [Bl]; positivity
  have hsumv : ∀ u : Bp T, ∑ z : Bp T, Real.exp (-(ρ * T.dF u.1 z.1)) ≤ cT := by
    intro u
    dsimp only [ρ, cT]
    rw [Finset.sum_coe_sort (detB T.toDomSeq)
      (fun z => Real.exp (-(7 / 16 * δ * T.dF u.1 z)))]
    exact T.summation_fine (by norm_num) hδ hsumT u.2
  have hsumu : ∀ u : Bp S, ∑ z : Bp S, Real.exp (-(τ * S.dF u.1 z.1)) ≤ cS := by
    intro u
    dsimp only [τ, cS]
    rw [Finset.sum_coe_sort (detB S.toDomSeq)
      (fun z => Real.exp (-(7 / 64 * δ * S.dF u.1 z)))]
    exact S.summation_fine (by norm_num) hδ hsumS u.2
  have hcT : 0 ≤ cT := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsumv ⟨y₀, hy₀⟩)
  have hcS : 0 ≤ cS := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsumu y)
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum_inst S hsum y)
  have hr : r < 1 := by
    let k := Cw S N δ α C1 C2 / (S.L : ℝ) ^ S.mM
    change 48 * max 0 k * c < 1
    by_cases hk : 0 ≤ k
    · simpa only [max_eq_right hk] using hsmall
    · simp [max_eq_left (le_of_not_ge hk)]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hK₀ : 0 ≤ K := by dsimp only [K]; positivity
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  obtain ⟨hKl, h1⟩ := clipped_green_values_at_given_distance hM hR hme heM hD hG U q hq
    frame hcommT hKT y₀ hy₀ f hm hf hsupp
  have h2 (z : Fine) : ‖Fl (Fl f) z‖ ≤ (S.L : ℝ) ^ (2 * T.toDomSeq.sc z) *
      ((Bl ^ 2 * J * cT * m) * Real.exp (-(ρ * S.dF (bc T.toDomSeq z) y₀))) := by
    have hv := clipped_block_green_square_profile hG T U C frame hcommT hKT hδ.le
      j (sc_cube_le_succ hM hR hqt hme heM) hsumv ⟨y₀, hy₀⟩ f hm hf hsupp z
    have hd := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) (bc T.toDomSeq z) y₀
    change S.dF (bc T.toDomSeq z) y₀ ≤ T.dF (bc T.toDomSeq z) y₀ at hd
    have hL : T.L = S.L := rfl
    simp only [hL] at hv
    refine hv.trans ?_
    have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
    have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hd hρ))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
  have hdiff (g : Form) (hg : Q g = g) {p : ℝ} (hp : 0 ≤ p)
      (hgp : ∀ z : Fine, ‖Fl g z‖ ≤ (S.L : ℝ) ^ (2 * T.toDomSeq.sc z) *
        (p * Real.exp (-(ρ * S.dF (bc T.toDomSeq z) y₀)))) (z : Fine) :
      ‖(F * Q - Fl) g z‖ ≤ K * p * a z * (E * Real.exp (-(σ * S.dF (bc S.toDomSeq z) y₀))) := by
    have hh := block_green_clip_quantitative hM hR hme heM hD hG U hM3 hC10 hC1 hC20
      hC2 hsum hframe hK hsmall hcomm q hq hU hWS hWT hKl y₀ hy g hg hp hgp z
    change ‖F (Q g) z - Fl g z‖ ≤ _
    rw [hg]
    refine hh.trans (le_of_eq ?_)
    dsimp only [K, B, c, r, a, E, ρ, σ, ℓ, δ]
    ring
  let w : Form := (F * Q - Fl) f
  have hw (u : Bp S) : nrmB S w u ≤
      (K * (Bl * m) * E) * (S.L : ℝ) ^ (2 * S.toDomSeq.sc u.1) *
      Real.exp (-(ρ / 2 * S.dF u.1 y₀)) := by
    refine nrmB_le_of (by positivity) fun z hz => ?_
    have hh := hdiff f hsrc (mul_nonneg hBl hm) h1 z
    dsimp only [a] at hh
    rw [bc_of_mem_blk S.toDomSeq u.2 hz, sc_of_mem_blk S u.2 hz] at hh
    have hrate : ρ / 2 = σ := by dsimp only [ρ, σ]; ring
    rw [hrate]
    exact hh.trans (le_of_eq (by ring))
  have hpow (u v : Bp S) : (S.L : ℝ) ^ (2 * S.toDomSeq.sc v.1) ≤
      (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (2 * S.toDomSeq.sc u.1) *
        Real.exp (2 * ε * S.dF u.1 v.1) := by
    calc
      _ = ((S.L : ℝ) ^ S.toDomSeq.sc v.1) ^ 2 := by rw [pow_mul']
      _ ≤ (S.L * (S.L : ℝ) ^ S.toDomSeq.sc u.1 * Real.exp (ε * S.dF u.1 v.1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (pow_sc_le_dF S u.1 v.1).1 2
      _ = _ := by rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← pow_mul']; congr 2; push_cast; ring
  have hερ : 2 * ε ≤ ρ / 2 := by dsimp only [ε, ρ, δ]; linarith only [hε]
  have hε₀ : 0 ≤ ε :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) (by positivity)
  have hfirst := chain_pow_bound F hB (by dsimp only [ρ]; positivity) hε₀ hερ
    (by positivity : 0 ≤ K * (Bl * m) * E)
    (block_scalar_green_kernel hG hM hR hme heM hD U hM3 hC10 hC1 hC20 hC2
      hsum hframe hK hsmall hcomm) hpow
    (fun u => by simpa only [show ρ / 4 = τ by dsimp only [ρ, τ]; ring] using hsumu u)
    w hw y
  have hQFl : Q (Fl f) = Fl f := (Gp_supp T hG U 1 C _ _ f).1
  have hsecond := hdiff (Fl f) hQFl (by positivity : 0 ≤ Bl ^ 2 * J * cT * m) h2 x
  have he := congrFun
    (LinearMap.congr_fun (block_green_clip_square_identity hG (T := T) U C F) f) x
  change F (F (Q f)) x - Fl (Fl f) x = F w x + (F * Q - Fl) (Fl f) x at he
  rw [hsrc] at he
  change ‖F (F f) x - Fl (Fl f) x‖ ≤ (B * a x ^ 2 * (K * Bl * (S.L : ℝ) ^ 2 * cS) +
      a x * (K * Bl ^ 2 * J * cT)) * (m * (E * Real.exp (-(τ * S.dF y.1 y₀))))
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have hlhs := (norm_le_nrmB (F w) y (mem_blk_bc S x)).trans hfirst
  have hsc : S.toDomSeq.sc y.1 = S.toDomSeq.sc x := sc_bc S.toDomSeq x
  rw [hsc, show ρ / 4 = τ by dsimp only [ρ, τ]; ring] at hlhs
  have hexp : Real.exp (-(σ * S.dF y.1 y₀)) ≤ Real.exp (-(τ * S.dF y.1 y₀)) := by
    refine Real.exp_le_exp.mpr ?_
    dsimp only [σ, τ]
    nlinarith only [mul_nonneg hδ.le (S.dF_nonneg y.1 y₀)]
  have hsnd : ‖(F * Q - Fl) (Fl f) x‖ ≤
      K * (Bl ^ 2 * J * cT * m) * a x * (E * Real.exp (-(τ * S.dF y.1 y₀))) :=
    hsecond.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hE)
      (by dsimp only [a]; positivity))
  refine (add_le_add hlhs hsnd).trans (le_of_eq ?_)
  dsimp only [a]
  ring

end WalkLocal
end CoreLean
