module

public import CoreLean.OldTerms
public import CoreLean.ParamLocR
public import CoreLean.PhiBox
public import CoreLean.ParamFinalA

@[expose] public section

/-! # `lem:remainder-local`, RL4b-2a: the field on the bonds of a plaquette in the unit of its layer

The proof of `lem:remainder-local`: "On a plaquette of layer `j` we use the field and its covariant first differences in
units `a_j`." The corners `x`, `x + e_μ`, `x + e_ν` of a plaquette with the first corner `x` are neighbours of `x`, whose
scales differ from that of `x` by at most one (`sc_le_succ_of_dF`, `dF_unit_le`); in the unit `a = a_{j(x)}/L` the values
of a form `A` at the four bonds and its two covariant differences at `x` are bounded by the norms `‖A‖_y` of the blocks
of the corners (`site_le_yNorm`): `plaq_bonds_of_yNorm`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldBlocks Transports SFBounds
  MovedPlaquette

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- The block of a site as a point of `𝐁`. -/
abbrev blkOf (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩

/-- **A neighbour has a block spacing of at least `a_{j(x)}/L`.** -/
lemma spacing_div_le_of_unit (hRM : (S.L : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hRM1 : 1 ≤ S.R * S.L ^ S.mM)
    (x : Fine) (μ : Fin 4) :
    vectorBlockSpacing S x / S.L ≤ vectorBlockSpacing S (x + unit _ μ) := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hd := (dF_unit_le S hRM1 x μ).1
  rw [S.dF_comm] at hd
  have hsc := sc_le_succ_of_dF (S := S) (lt_of_le_of_lt hd hRM)
  unfold vectorBlockSpacing
  rw [div_le_iff₀ hL, mul_assoc, ← pow_succ]
  have h1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hsc) (a0_pos S).le

/-- The unit of a plaquette with the first corner `x`: `max(a₀, a_{j(x)}/L)`. -/
def plaqUnit (x : Fine) : ℝ := max (a0 S) (vectorBlockSpacing S x / S.L)

lemma a0_le_spacing (z : Fine) : a0 S ≤ vectorBlockSpacing S z := by
  unfold vectorBlockSpacing
  have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc z := one_le_pow₀ (by exact_mod_cast S.Lpos)
  nlinarith [a0_pos S]

/-- **The unit of a plaquette is at most the block spacing of each of its corners.** -/
lemma plaqUnit_le (hRM : (S.L : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hRM1 : 1 ≤ S.R * S.L ^ S.mM) (x : Fine)
    (μ : Fin 4) : plaqUnit x ≤ vectorBlockSpacing S x ∧ plaqUnit x ≤ vectorBlockSpacing S (x + unit _ μ) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  refine ⟨max_le (a0_le_spacing x) (div_le_self (vectorBlockSpacing_pos S x).le hL1),
    max_le (a0_le_spacing _) (spacing_div_le_of_unit hRM hRM1 x μ)⟩

/-- **The field on the bonds of a plaquette in its unit.** -/
theorem plaq_bonds_of_yNorm (hRM : (S.L : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hRM1 : 1 ≤ S.R * S.L ^ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (A : Forms) (x : Fine) (μ ν : Fin 4) :
    let a := plaqUnit x
    a * ‖A μ x‖ ≤ yNorm U β A (blkOf x) ∧ a * ‖A ν (x + unit _ μ)‖ ≤ yNorm U β A (blkOf (x + unit _ μ)) ∧
      a * ‖A μ (x + unit _ ν)‖ ≤ yNorm U β A (blkOf (x + unit _ ν)) ∧ a * ‖A ν x‖ ≤ yNorm U β A (blkOf x) ∧
      a ^ 2 * ‖Dcov U A (a0 S) μ ν x‖ ≤ yNorm U β A (blkOf x) ∧
      a ^ 2 * ‖Dcov U A (a0 S) ν μ x‖ ≤ yNorm U β A (blkOf x) := by
  intro a
  have hsp : ∀ z : Fine, 0 < vectorBlockSpacing S z := vectorBlockSpacing_pos S
  have ha0 : 0 ≤ a := le_trans (a0_pos S).le (le_max_left _ _)
  have hax : a ≤ vectorBlockSpacing S x := (plaqUnit_le hRM hRM1 x μ).1
  -- the value at a corner `z` with `a ≤ a_z`
  have hval : ∀ (z : Fine) (κ : Fin 4), a ≤ vectorBlockSpacing S z → a * ‖A κ z‖ ≤ yNorm U β A (blkOf z) := by
    intro z κ haz
    have h := (site_le_yNorm U β A z).1
    have hκ : ‖A κ z‖ ≤ ‖fun i => A i z‖ := norm_le_pi_norm (fun i => A i z) κ
    calc a * ‖A κ z‖ ≤ vectorBlockSpacing S z * ‖fun i => A i z‖ :=
          mul_le_mul haz hκ (norm_nonneg _) (hsp z).le
      _ ≤ _ := h
  -- the differences at `x`
  have hdiff : ∀ κ κ' : Fin 4, a ^ 2 * ‖Dcov U A (a0 S) κ κ' x‖ ≤ yNorm U β A (blkOf x) := by
    intro κ κ'
    have h := (site_le_yNorm U β A x).2
    have he : Dcov U A (a0 S) κ κ' x = Dfw (PairConcrete.aC S) U κ (A κ') x := rfl
    have hκ : ‖Dfw (PairConcrete.aC S) U κ (A κ') x‖ ≤
        ‖fun i : Fin 4 × Fin 4 => Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖ :=
      norm_le_pi_norm (fun i : Fin 4 × Fin 4 => Dfw (PairConcrete.aC S) U i.1 (A i.2) x) (κ, κ')
    rw [he]
    calc a ^ 2 * ‖Dfw (PairConcrete.aC S) U κ (A κ') x‖ ≤
          vectorBlockSpacing S x ^ 2 * ‖fun i : Fin 4 × Fin 4 => Dfw (PairConcrete.aC S) U i.1 (A i.2) x‖ :=
          mul_le_mul (pow_le_pow_left₀ ha0 hax 2) hκ (norm_nonneg _) (by positivity)
      _ ≤ _ := h
  exact ⟨hval x μ hax, hval _ ν (plaqUnit_le hRM hRM1 x μ).2, hval _ μ (plaqUnit_le hRM hRM1 x ν).2,
    hval x ν hax, hdiff μ ν, hdiff ν μ⟩

/-- **The support of `ζ_□` has at most `(2L^{m_M+n})⁴` sites.** -/
theorem card_stepZeta_support (hmM : 1 ≤ S.mM) (n : ℕ) (k : Fin 4 → Fin (StepCubes.stepQ S n)) :
    (Finset.univ.filter fun x : Fine => StepCubes.stepZeta S n k x ≠ 0).card ≤ (2 * S.L ^ (S.mM + n)) ^ 4 := by
  classical
  set P := S.L ^ (S.mM + n) with hP
  have heta := eta_pos (k := S.k) S.Lpos
  have hs : StepCubes.stepSide S n = (P : ℝ) * eta S.L S.k := by
    simp only [StepCubes.stepSide, sp, hP]; push_cast; ring
  have hPodd : Odd P := (S.L_odd).pow
  obtain ⟨h, hh⟩ := hPodd
  have hP3 : (3 : ℝ) ≤ P := by
    have : 3 ≤ P := le_trans S.three_le_L (Nat.le_self_pow (by omega) _)
    exact_mod_cast this.trans le_rfl
  -- the fine site `z` half a fine spacing below the corner of `□`
  set w : Fin 4 → ℝ := fun ν => ((k ν : ℕ) * P + h : ℕ) * eta S.L S.k
  have hmem : projT (ellT S.L S.mT) w ∈ S.TL 0 := by
    intro ν
    refine ⟨((k ν : ℕ) * P + h : ℕ), ?_⟩
    show ((w ν : ℝ) : AddCircle (ellT S.L S.mT)) = _
    simp [w, sp]
  rw [SeqDom.TL, ← range_emb (N := SequenceAverages.N0 S) S.Lpos (SequenceAverages.N0_eq S)] at hmem
  obtain ⟨z, hz⟩ := hmem
  have hzν : ∀ ν, S.ef z ν = ((w ν : ℝ) : AddCircle (ellT S.L S.mT)) := fun ν => congrFun hz ν
  have hsub : (Finset.univ.filter fun x : Fine => StepCubes.stepZeta S n k x ≠ 0) ⊆
      Fintype.piFinset fun ν => Finset.univ.filter fun t : ZMod (SequenceAverages.N0 S) => Blocks.cd (t - z ν) < P := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Fintype.mem_piFinset]
    intro ν
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hsupp := StepCubes.cubeZeta_support (ellT S.L S.mT) (StepCubes.stepSide S n)
      (StepCubes.stepSide_pos S n) k (S.ef x) hx.2
    -- the distance of `x` from `z`
    have hcd : Blocks.cd (x ν - z ν) ≤ Blocks.dinf x z := by
      unfold Blocks.dinf
      exact Finset.le_sup (f := fun ν => Blocks.cd (x ν - z ν)) (Finset.mem_univ ν)
    have hd := dist_ef_eq (S := S) x z
    have hdx : dist (S.ef x) (S.ef z) < (2 / 3 * StepCubes.stepSide S n + eta S.L S.k / 2) := by
      rw [dist_pi_lt_iff (by have := StepCubes.stepSide_pos S n; positivity)]
      intro μ
      have h1 := hsupp μ
      rw [← RetainedSmallField.norm_eq_abs_rep] at h1
      rw [dist_eq_norm, hzν μ]
      have e : S.ef x μ - ((w μ : ℝ) : AddCircle (ellT S.L S.mT)) =
          (S.ef x μ - ((StepCubes.stepSide S n * ((k μ : ℕ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT))) +
          (((StepCubes.stepSide S n * ((k μ : ℕ) + 1 / 2) - w μ : ℝ)) : AddCircle (ellT S.L S.mT)) := by
        rw [AddCircle.coe_sub]; abel
      rw [e]
      have h2 : ‖(((StepCubes.stepSide S n * ((k μ : ℕ) + 1 / 2) - w μ : ℝ)) : AddCircle (ellT S.L S.mT))‖ ≤
          eta S.L S.k / 2 := by
        have : StepCubes.stepSide S n * ((k μ : ℕ) + 1 / 2) - w μ = eta S.L S.k / 2 := by
          simp only [w, hs]; push_cast; rw [hh]; push_cast; ring
        rw [this]
        have h0 := CoreLean.norm_coe_sub_le (p := ellT S.L S.mT) (eta S.L S.k / 2) 0
        rw [AddCircle.coe_zero, sub_zero, sub_zero, abs_of_pos (by positivity)] at h0
        exact h0
      calc ‖_ + _‖ ≤ _ := norm_add_le _ _
        _ < 2 / 3 * StepCubes.stepSide S n + eta S.L S.k / 2 := by linarith
    rw [hd, hs, SequenceAverages.a0] at hdx
    have ha0 : SequenceAverages.a0 S = eta S.L S.k := rfl
    have hlt : (Blocks.dinf x z : ℝ) < P := by
      have h3 : (Blocks.dinf x z : ℝ) * eta S.L S.k < (2 / 3 * (P * eta S.L S.k) + eta S.L S.k / 2) := by
        simpa [ha0] using hdx
      have h4 : (Blocks.dinf x z : ℝ) < 2 / 3 * P + 1 / 2 := by
        by_contra hc
        push Not at hc
        nlinarith
      linarith
    exact lt_of_le_of_lt (by exact_mod_cast hcd) (by exact_mod_cast hlt)
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  calc ∏ ν : Fin 4, (Finset.univ.filter fun t : ZMod (SequenceAverages.N0 S) => Blocks.cd (t - z ν) < P).card
      ≤ ∏ _ν : Fin 4, 2 * P := Finset.prod_le_prod fun ν _ => card_cd_lt (z ν) P
    _ = (2 * P) ^ 4 := by simp

/-- `ω^{(n−j−2)₊}L^{4(n−j)} ≤ L⁸` for `ωL⁸ ≤ 1`. -/
lemma site_weight {L ω : ℝ} (hL : 1 ≤ L) (hω0 : 0 ≤ ω) (hωL : ω * L ^ 8 ≤ 1) (j n : ℕ) (hj : j ≤ n) :
    ω ^ (n - j - 2) * L ^ (4 * (n - j)) ≤ L ^ 8 := by
  by_cases h : n - j ≤ 2
  · have e : n - j - 2 = 0 := by omega
    rw [e, pow_zero, one_mul]
    exact pow_le_pow_right₀ hL (by omega)
  · obtain ⟨m, hm⟩ : ∃ m, n - j = m + 3 := ⟨n - j - 3, by omega⟩
    have e1 : n - j - 2 = m + 1 := by omega
    rw [e1, hm]
    have hL0 : 0 ≤ L := by linarith
    have h1 : ω ^ (m + 1) * L ^ (8 * (m + 1)) ≤ 1 := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_one₀ (by positivity) hωL
    have h2 : L ^ (4 * (m + 3)) = L ^ (4 * (m + 1)) * L ^ 8 := by rw [← pow_add]; ring_nf
    have h3 : L ^ (4 * (m + 1)) ≤ L ^ (8 * (m + 1)) := pow_le_pow_right₀ hL (by omega)
    rw [h2, ← mul_assoc]
    have h4 : ω ^ (m + 1) * L ^ (4 * (m + 1)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h3 (pow_nonneg hω0 _)).trans h1
    have h5 : (0 : ℝ) ≤ L ^ 8 := by positivity
    nlinarith

variable [NeZero N]

/-- **The bound of `f_□`** at a cube of the step: for a form `𝐀₀` with `‖𝐀₀‖_y ≤ ρ/2` and an increment `Δ` with
`‖Δ‖_y ≤ (η₀/5)ω^{(n − j(y) − 1)₊}` (`eq:step-field-block`), `ωL⁸ ≤ 1`, at a configuration whose plaquettes in the
support of `ζ_□` are small in their units, `|Φ_□(𝐀₀ + Δ) − Φ_□(𝐀₀)| ≤ 252·16(√Nα + 10ρ)(η₀/5)L^{12}M⁴`. -/
theorem fBox_bound (hmM : 1 ≤ S.mM) (hRM : (S.L : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hRM1 : 1 ≤ S.R * S.L ^ S.mM)
    (n : ℕ) (k : Fin 4 → Fin (StepCubes.stepQ S n)) (hsc : ∀ x : Fine, S.toDomSeq.sc x ≤ n)
    (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (A₀ Δ : Forms) {ρ α η₀ ω : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ 1 / 512)
    (hα : 0 ≤ α) (hsm : Real.sqrt N * α ≤ 1 / 512) (hη₀ : 0 < η₀) (h4 : 4 * (η₀ / 5) ≤ ρ) (hω : 0 < ω)
    (hωL : ω * (S.L : ℝ) ^ 8 ≤ 1)
    (hA₀ : ∀ y : Bp S, yNorm U β A₀ y ≤ ρ / 2)
    (hΔ : ∀ y : Bp S, yNorm U β Δ y ≤ η₀ / 5 * ω ^ (n - S.toDomSeq.sc y.1 - 1))
    (hU : ∀ x : Fine, StepCubes.stepZeta S n k x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
      (Δ μ x = 0 ∧ Δ ν (x + unit _ μ) = 0 ∧ Δ μ (x + unit _ ν) = 0 ∧ Δ ν x = 0) ∨
      (∀ Z : Mat, ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖) ∧ (∀ Z : Mat, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖) ∧
      hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤ α * (a0 S / plaqUnit x) ^ 2) :
    ‖DirectAction.phiBox (StepCubes.stepZeta S n k) U (a0 S) (A₀ + Δ) -
        DirectAction.phiBox (StepCubes.stepZeta S n k) U (a0 S) A₀‖ ≤
      252 * 16 * (Real.sqrt N * α + 10 * ρ) * (η₀ / 5) * (S.L : ℝ) ^ 12 * (S.L : ℝ) ^ (4 * S.mM) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := by linarith
  have hω1 : ω ≤ 1 := by
    have : (1 : ℝ) ≤ (S.L : ℝ) ^ 8 := one_le_pow₀ hL1
    nlinarith
  set d : Fine → ℝ := fun x => η₀ / 5 * ω ^ (n - S.toDomSeq.sc x - 2) with hd
  have hdle : ∀ x, d x ≤ η₀ / 5 := fun x => by
    have := pow_le_one₀ hω.le hω1 (n := n - S.toDomSeq.sc x - 2)
    simp only [hd]; nlinarith
  have hdpos : ∀ x, 0 < d x := fun x => by simp only [hd]; positivity
  -- the corners of a plaquette
  have hcorner : ∀ (x : Fine) (μ : Fin 4), η₀ / 5 * ω ^ (n - S.toDomSeq.sc (x + unit _ μ) - 1) ≤ d x := by
    intro x μ
    have hdF := (dF_unit_le S hRM1 x μ).1
    have hs1 := sc_le_succ_of_dF (S := S) (lt_of_le_of_lt hdF hRM)
    simp only [hd]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hω.le hω1 (by omega)) (by positivity)
  have hcorner0 : ∀ x : Fine, η₀ / 5 * ω ^ (n - S.toDomSeq.sc x - 1) ≤ d x := fun x => by
    simp only [hd]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hω.le hω1 (by omega)) (by positivity)
  have hΔs : ∀ z : Fine, yNorm U β Δ (blkOf z) ≤ η₀ / 5 * ω ^ (n - S.toDomSeq.sc z - 1) := fun z => by
    have h := hΔ (blkOf z)
    rwa [show S.toDomSeq.sc (blkOf z).1 = S.toDomSeq.sc z from sc_bc S.toDomSeq z] at h
  -- the hypotheses of `phiBox_lipschitz`
  have hx : ∀ x, StepCubes.stepZeta S n k x ≠ 0 → a0 S ≤ plaqUnit x ∧ 0 ≤ α ∧ 0 < d x ∧ 4 * d x ≤ ρ ∧
      Real.sqrt N * α ≤ 1 / 512 ∧ ∀ μ ν : Fin 4, μ < ν →
        (Δ μ x = 0 ∧ Δ ν (x + unit _ μ) = 0 ∧ Δ μ (x + unit _ ν) = 0 ∧ Δ ν x = 0) ∨
        (∀ Z : Mat, ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖) ∧ (∀ Z : Mat, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖) ∧
        hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤ α * (a0 S / plaqUnit x) ^ 2 ∧
        (plaqUnit x * ‖A₀ μ x‖ ≤ ρ / 2 ∧ plaqUnit x * ‖A₀ ν (x + unit _ μ)‖ ≤ ρ / 2 ∧
          plaqUnit x * ‖A₀ μ (x + unit _ ν)‖ ≤ ρ / 2 ∧ plaqUnit x * ‖A₀ ν x‖ ≤ ρ / 2 ∧
          plaqUnit x ^ 2 * ‖Dcov U A₀ (a0 S) μ ν x‖ ≤ ρ ∧ plaqUnit x ^ 2 * ‖Dcov U A₀ (a0 S) ν μ x‖ ≤ ρ) ∧
        (plaqUnit x * ‖Δ μ x‖ ≤ d x ∧ plaqUnit x * ‖Δ ν (x + unit _ μ)‖ ≤ d x ∧
          plaqUnit x * ‖Δ μ (x + unit _ ν)‖ ≤ d x ∧ plaqUnit x * ‖Δ ν x‖ ≤ d x ∧
          plaqUnit x ^ 2 * ‖Dcov U Δ (a0 S) μ ν x‖ ≤ 2 * d x ∧ plaqUnit x ^ 2 * ‖Dcov U Δ (a0 S) ν μ x‖ ≤ 2 * d x) := by
    intro x hζ
    refine ⟨le_max_left _ _, hα, hdpos x, by linarith [hdle x], hsm, fun μ ν hμν => ?_⟩
    refine (hU x hζ μ ν hμν).imp_right fun ⟨hU1, hU2, hU3⟩ => ?_
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := plaq_bonds_of_yNorm hRM hRM1 U β A₀ x μ ν
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := plaq_bonds_of_yNorm hRM hRM1 U β Δ x μ ν
    have hd2 : d x ≤ 2 * d x := by linarith [hdpos x]
    refine ⟨hU1, hU2, hU3, ⟨a1.trans (hA₀ _), a2.trans (hA₀ _), a3.trans (hA₀ _), a4.trans (hA₀ _),
      a5.trans ((hA₀ _).trans (by linarith)), a6.trans ((hA₀ _).trans (by linarith))⟩,
      ⟨b1.trans ((hΔs x).trans (hcorner0 x)), b2.trans ((hΔs _).trans (hcorner x μ)),
        b3.trans ((hΔs _).trans (hcorner x ν)), b4.trans ((hΔs x).trans (hcorner0 x)),
        b5.trans (((hΔs x).trans (hcorner0 x)).trans hd2), b6.trans (((hΔs x).trans (hcorner0 x)).trans hd2)⟩⟩
  have hlip := DirectAction.phiBox_lipschitz (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) U A₀ Δ
    (StepCubes.stepZeta S n k) (StepCubes.stepZeta_nonneg S n k) (a0_pos S) hρ hρs plaqUnit (fun _ => α) d hx
  refine hlip.trans ?_
  -- the weight of a site
  set c := 252 * (Real.sqrt N * α + 10 * ρ) * (η₀ / 5) * (S.L : ℝ) ^ 12 / (S.L : ℝ) ^ (4 * n) with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hsite : ∀ x : Fine, StepCubes.stepZeta S n k x * (6 * (42 * d x * (Real.sqrt N * α + 10 * ρ) *
      (a0 S / plaqUnit x) ^ 4)) ≤ if StepCubes.stepZeta S n k x ≠ 0 then c else 0 := by
    intro x
    split_ifs with hζ
    · have hζ1 := StepCubes.stepZeta_le_one S n k x
      have hζ0 := StepCubes.stepZeta_nonneg S n k x
      set j := S.toDomSeq.sc x
      have hj := hsc x
      -- `(a₀/a(x))⁴ ≤ L⁴/L^{4j}`
      have hunit : a0 S / plaqUnit x ≤ (S.L : ℝ) / (S.L : ℝ) ^ j := by
        have h1 : vectorBlockSpacing S x / S.L ≤ plaqUnit x := le_max_right _ _
        have h2 : vectorBlockSpacing S x / S.L = a0 S * ((S.L : ℝ) ^ j / S.L) := by
          unfold vectorBlockSpacing; ring
        have hpos : 0 < a0 S * ((S.L : ℝ) ^ j / S.L) := by have := a0_pos S; positivity
        rw [h2] at h1
        rw [div_le_div_iff₀ (lt_of_lt_of_le hpos h1) (by positivity)]
        calc a0 S * (S.L : ℝ) ^ j = (a0 S * ((S.L : ℝ) ^ j / S.L)) * S.L := by field_simp
          _ ≤ plaqUnit x * S.L := by gcongr
          _ = S.L * plaqUnit x := by ring
      have hu0 : 0 ≤ a0 S / plaqUnit x := div_nonneg (a0_pos S).le (le_trans (a0_pos S).le (le_max_left _ _))
      have hu4 : (a0 S / plaqUnit x) ^ 4 ≤ ((S.L : ℝ) / (S.L : ℝ) ^ j) ^ 4 := pow_le_pow_left₀ hu0 hunit 4
      have hw := site_weight hL1 hω.le hωL j n hj
      -- `d(x)(a₀/a(x))⁴ ≤ (η₀/5)L¹²/L^{4n}`
      have hLn : (S.L : ℝ) ^ (4 * n) = (S.L : ℝ) ^ (4 * (n - j)) * ((S.L : ℝ) ^ j) ^ 4 := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := by positivity
      have hdx : d x * ((S.L : ℝ) / (S.L : ℝ) ^ j) ^ 4 ≤ η₀ / 5 * (S.L : ℝ) ^ 12 / (S.L : ℝ) ^ (4 * n) := by
        simp only [hd]
        rw [div_pow, hLn, le_div_iff₀ (by positivity)]
        have hL4 : (S.L : ℝ) ^ 12 = (S.L : ℝ) ^ 8 * (S.L : ℝ) ^ 4 := by rw [← pow_add]
        rw [hL4]
        have : η₀ / 5 * ω ^ (n - j - 2) * ((S.L : ℝ) ^ 4 / ((S.L : ℝ) ^ j) ^ 4) *
            ((S.L : ℝ) ^ (4 * (n - j)) * ((S.L : ℝ) ^ j) ^ 4) =
            η₀ / 5 * (S.L : ℝ) ^ 4 * (ω ^ (n - j - 2) * (S.L : ℝ) ^ (4 * (n - j))) := by
          field_simp
        rw [this]
        have hη5 : 0 ≤ η₀ / 5 * (S.L : ℝ) ^ 4 := by positivity
        calc η₀ / 5 * (S.L : ℝ) ^ 4 * (ω ^ (n - j - 2) * (S.L : ℝ) ^ (4 * (n - j))) ≤
            η₀ / 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ 8 := mul_le_mul_of_nonneg_left hw hη5
          _ = _ := by ring
      have hK : 0 ≤ Real.sqrt N * α + 10 * ρ := by positivity
      calc StepCubes.stepZeta S n k x * (6 * (42 * d x * (Real.sqrt N * α + 10 * ρ) * (a0 S / plaqUnit x) ^ 4))
          ≤ 1 * (6 * (42 * d x * (Real.sqrt N * α + 10 * ρ) * (a0 S / plaqUnit x) ^ 4)) := by
            gcongr
        _ = 252 * (Real.sqrt N * α + 10 * ρ) * (d x * (a0 S / plaqUnit x) ^ 4) := by ring
        _ ≤ 252 * (Real.sqrt N * α + 10 * ρ) * (d x * ((S.L : ℝ) / (S.L : ℝ) ^ j) ^ 4) := by
            gcongr
        _ ≤ 252 * (Real.sqrt N * α + 10 * ρ) * (η₀ / 5 * (S.L : ℝ) ^ 12 / (S.L : ℝ) ^ (4 * n)) := by gcongr
        _ = c := by rw [hc]; ring
    · push Not at hζ
      rw [hζ, zero_mul]
  calc ∑ x, StepCubes.stepZeta S n k x * (6 * (42 * d x * (Real.sqrt N * α + 10 * ρ) * (a0 S / plaqUnit x) ^ 4))
      ≤ ∑ x : Fine, (if StepCubes.stepZeta S n k x ≠ 0 then c else 0) := Finset.sum_le_sum fun x _ => hsite x
    _ = (Finset.univ.filter fun x : Fine => StepCubes.stepZeta S n k x ≠ 0).card * c := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * S.L ^ (S.mM + n) : ℕ) : ℝ) ^ 4 * c := by
        gcongr
        exact_mod_cast card_stepZeta_support hmM n k
    _ = 252 * 16 * (Real.sqrt N * α + 10 * ρ) * (η₀ / 5) * (S.L : ℝ) ^ 12 * (S.L : ℝ) ^ (4 * S.mM) := by
        rw [hc]
        push_cast
        have hLn : ((S.L : ℝ) ^ (S.mM + n)) ^ 4 = (S.L : ℝ) ^ (4 * S.mM) * (S.L : ℝ) ^ (4 * n) := by
          rw [← pow_mul, ← pow_add]; ring_nf
        rw [mul_pow, hLn]
        field_simp
        ring

end WalkFamilies
end CoreLean
