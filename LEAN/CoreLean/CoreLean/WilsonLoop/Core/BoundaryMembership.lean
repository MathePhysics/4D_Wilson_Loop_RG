module

public import CoreLean.WilsonLoop.Core.EvaluationPairs
public import CoreLean.WilsonLoop.Core.BoundaryMoveSize
public import CoreLean.WilsonLoop.Core.JoinedPairs
public import CoreLean.FieldBoundsCongr
public import CoreLean.LAIVReal

/-!
# The boundary terms at the pairs of the step

`cor:boundary-membership` (Core, `BALABAN_CORE.tex`): a boundary term whose domain contains the pairs which are joined to real pairs
within `𝔈_j(X^♮; θρ)`, at every rotation and every boundary field, is defined and bounded at the pairs of the step, so that its function `Φ_𝐁` satisfies the hypothesis
of `prop:boundary-potentials` (`BoundaryRead.guardedFam`). For a relic term which depends on the pending variables this is asked only of
the pairs which leave room near the anchors and satisfy the anchor condition, and of the rotations with the bound at the anchors
(`BoundaryRead.guardedFam_relic`).

* `fieldBounds_sum_cut`: `lem:step-pairs`(ii).
* `MovePair`: the pair which is moved, and the part of its domain; `MovePair.joined`, `MovePair.hasRoom`, `MovePair.anchorMove`.
* `BoundaryRead`: the pair on the domain `Y_τ`, the domain `X^♮`, the numbers, and the rotation and the boundary field of a term.
* `PairData.HasRoom`: the quantities of (E1), (E3), (E4) at the sites near the anchors.
* `AnchorMove`: the anchor condition `eq:anchor-move`.
* `EvalFamily`: the families of pairs of `𝔈_j(X; θρ)` along which two values of a relic term are compared.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField AverageHolo SequenceIndex RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

/-- **`lem:step-pairs`(ii)**: the three numbers of `(t + ∑_□ τ_□ζ_□)𝓗` are at most `(|t| + (1 + 3c_ζ)∑_□|τ_□|)h`. -/
theorem fieldBounds_sum_cut {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {n : ℕ} (hn : n ≤ S.k) {U : Cfg[S]}
    (hU : ∀ μ x, U μ x ∈ G.carrier) {β : ℝ} (hβ1 : β ≤ 1) {h c : ℝ} (hc0 : 0 ≤ c) {H : Forms[S]} (hH : FieldBounds S X n U β h H)
    {ι : Type*} (T : Finset ι) {ζ : ι → Fine[S] → ℝ} (hζ : ∀ i ∈ T, ZetaBounds S X n c (ζ i)) (t : ℂ) (τ : ι → ℂ) :
    FieldBounds S X n U β ((‖t‖ + (1 + 3 * c) * ∑ i ∈ T, ‖τ i‖) * h) (scaleForm (fun x => t + ∑ i ∈ T, τ i * ζ i x) H) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have e : scaleForm (fun x => t + ∑ i ∈ (∅ : Finset ι), τ i * ζ i x) H = t • H := by
      funext μ x
      simp [scaleForm_apply]
    rw [e, Finset.sum_empty, mul_zero, add_zero]
    exact hH.smul le_rfl
  | insert a T ha ih =>
    have e : scaleForm (fun x => t + ∑ i ∈ insert a T, τ i * ζ i x) H =
        scaleForm (fun x => t + ∑ i ∈ T, τ i * ζ i x) H + τ a • zetaField S (ζ a) H := by
      funext μ x
      show (t + ∑ i ∈ insert a T, τ i * ζ i x) • H μ x =
        (t + ∑ i ∈ T, τ i * ζ i x) • H μ x + τ a • (((ζ a x : ℝ) : ℂ) • H μ x)
      rw [Finset.sum_insert ha, smul_smul, ← add_smul]
      congr 1; ring
    rw [e, Finset.sum_insert ha]
    exact ((ih fun i hi => hζ i (Finset.mem_insert_of_mem hi)).add
      ((hH.zeta hn hU hβ1 hc0 (hζ a (Finset.mem_insert_self _ _))).smul le_rfl)).mono_h (le_of_eq (by ring))

section Read

variable {S : SeqDom} {n : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)

/-- The bonds with both ends in a set. -/
def bondsSet (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) : Set (Fin 4 × Fine[S]) :=
  {b | b.2 ∈ fineSet S X ∧ b.2 + unit _ b.1 ∈ fineSet S X}

/-- **The room of a pair**: at the sites of its domain in the set `Zs` the quantities of (E1), (E3), and (E4) are at most
`θc_{j,i} - b2^{-(n-i)}` times the radii. -/
def PairData.HasRoom {hG : G.LieInput} (Q : PairSetting hG S) (ρ : StepRadii) (n : ℕ) (b : ℝ) (Zs : Set Torus) (P : PairData S N) : Prop :=
  ∃ A' K ψ p, ExplicitConditions S G Q.βd P.Ω P.j (P.X ∩ Zs) (fun i => ρ.θ * layerFactor ρ.β P.j i - b * 2⁻¹ ^ (n - i)) ρ.ρ₀ ρ.ρ₁
    ρ.CJ P.Ub P.J P.U A' K ψ p

/-- **The anchor condition** `eq:anchor-move` for the field `𝔄` of a move, at the sites of `Za`, with the unit `a_m` and the number
`h = θ^mv_m4^{-(j-m)}`; the differences at a site are those of the plaquettes of `X`. -/
structure AnchorMove (S : SeqDom) (m : ℕ) (X Za : Set (Tor (ellT S.L S.mT))) (U : Cfg[S]) (𝔄 : Forms[S]) (h : ℝ) : Prop where
  bond : ∀ μ z, S.ef z ∈ Za → (μ, z) ∈ bondsSet S X → sp S.L S.k m * ‖𝔄 μ z‖ ≤ h
  plaq : ∀ μ ν z, S.ef z ∈ Za → PlaqIn (fineSet S X) μ ν z →
    sp S.L S.k m * ‖𝔄 ν z‖ + sp S.L S.k m ^ 2 * ‖Transports.gradU (aC S) U 𝔄 (μ, ν) z‖ ≤ h

/-- **A pair which a step moves**, on the part `X` of its domain: a pair `P` at scale `n + 1` which is joined to a real pair, the scale `j ≤ n` and the sequence `Ω` of a
term, the set `Xd ⊃ X` on which the form is read, and the bound `t_*` of the numbers of the form, with the factor `E` near the anchors. The sequence `S` is that of the pair;
the step which forms the term can have another. -/
structure MovePair {hG : G.LieInput} (Q : PairSetting hG S) (ρ : StepRadii) (𝓡 : Set (Root S N)) (P : PairData S N) (n j : ℕ) (Ω : ℕ → Set Torus) (X Xd : Set Torus)
    (ts E : ℝ) : Prop where
  complexified : G.carrier ≤ G.complexified
  L_le : 28 ≤ S.L
  M_le : 1 ≤ S.mM
  valid : ρ.IsValid N S.L
  n_lt : n + 1 ≤ S.k
  j_le : j ≤ n
  pair : PairData.IsJoined Q ρ 𝓡 .large P
  separated : P.IsSeparated
  scale : P.j = n + 1
  zero : Ω 0 = Set.univ
  anti : ∀ i < j, Ω (i + 1) ⊆ Ω i
  sequence : ∀ i ≤ j, Ω i ⊆ P.Ω i
  domain : X ⊆ P.X
  blocks_subset : X ⊆ Xd
  gauges : LayerGauges S G Q.Br Ω j X (fun i => ρ.θ * ρ.ρ₀ i) P.U
  ts_le_radius : ts ≤ ρ.ρ₂ n
  E_pos : 0 < E

/-- **What a step reads of a boundary term**: a pair `P` on a domain `Y_τ` at scale `n + 1`, the pair of `e^{ia₀A}U₀` with its
current plus a form `D`, which is zero at the background;
the set `𝔅` of the blocks on which the base is regular, which contain the support; the domain `X = X^♮` of the term at scale `j ≤ n` with its sequence `Ω`; the set `Xd ⊃ X` of the blocks on
which the form is read; the numbers; and a rotation and a boundary field for a term at
scale `n + 1`. The set `Zs` contains the sites next to the bonds of the boundary field, where the form is small with the factor `E`. -/
structure BoundaryRead {hG : G.LieInput} (Q : PairSetting hG S) (ρ : StepRadii) (𝓡 : Set (Root S N)) {h₀ : ℕ} {c C : ℝ}
    (K : MoveConst G h₀ c C) (P : PairData S N) (n j : ℕ) (Ω : ℕ → Set Torus) (X Xd Zs : Set Torus) (U₀ : Cfg[S]) (A D : Forms[S])
    (α : ℝ) (𝔅 : Set (BPt (oldSeq S n))) (ts E : ℝ) (rb : BoundaryRadii) (Ωb : ℕ → Finset Fine[S]) (Y : Finset Fine[S]) (Sb : ℕ → Set (Fin 4 × Fine[S]))
    (r : Fine[S] → GLN) (h : Fin j → Forms[S]) : Prop extends MovePair Q ρ 𝓡 P n j Ω X Xd ts E where
  config : P.Ub = moveC U₀ (aC S • A)
  current : P.J = CoreLean.current (aC S) hG P.Ub + D
  current_mem : ∀ ν x, D ν x ∈ G.lieC
  seq : MoveSeq h₀ (oldSeq S n)
  base : SmallMove G (oldSeq S n) c U₀ A 0 α 𝔅
  support_blocks : ∀ x ∈ Y, x ∈ blockSet (oldSeq S n) 𝔅
  ts_le : ts ≤ c
  E_le : E ≤ 1
  radii : rb.IsValid j
  field_le : ∀ i, rb.field i ≤ 1 / 16
  domains : ∀ i ≤ n + 1, ∀ x, x ∈ Ωb i ↔ S.ef x ∈ S.Ω i
  blocks : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → ∃ p₁ p₂ : BPt (oldSeq S n),
    MoveBlocks (oldSeq S n) U₀ α 𝔅 i p₁ p₂ μ (crd (oldSeq S n) i ((oldSeq S n).ef x)) ∧ ∀ ν z, (ν, z) ∈ bondsSet S Xd →
      z ∈ twoBlocks (oldSeq S n) p₁ p₂ → z + unit _ ν ∈ twoBlocks (oldSeq S n) p₁ p₂ →
        z ∈ fineSet S Zs ∧ z + unit _ ν ∈ fineSet S Zs
  rotation_le : ∀ i, 1 ≤ i → i ≤ j → 16 * (C * (ts / (S.L : ℝ) ^ (n - i))) ≤ rb.rotation i * 2⁻¹ ^ (n - i)
  move_le : ∀ i, i + 1 ≤ j → 8 * (C * (ts * E / (S.L : ℝ) ^ (n - (i + 1)))) ≤ 3 * (rb.field (i + 1) * 2⁻¹ ^ (n + 1 - (i + 1)))
  rotation_mem : ∀ x, r x ∈ G.complexified
  rotation : IsRotation (n := SequenceAverages.N0 S) G Ωb ⟨rb.rotation, 1, rb.field⟩ (n + 1) Y r
  boundary : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → h i μ x ∈ G.lieC ∧
    ‖h i μ x‖ < rb.field (i + 1) * (1 + 1 * 2⁻¹ ^ (n + 1 - (i + 1))) / 2

omit [NeZero N] in
/-- The part of a form on a set of bonds has its values in `𝔤^c`. -/
theorem cutForm_mem {W : Set (Fin 4 × Fine[S])} (hG : G.LieInput) {H : Forms[S]} (hH : ∀ ν x, H ν x ∈ G.lieC) (μ : Fin 4) (x : Fine[S]) :
    cutForm W H μ x ∈ G.lieC := by
  unfold cutForm
  split_ifs
  · exact hH μ x
  · exact (GaugeGroup.lieCSubmodule hG).zero_mem

namespace MovePair

variable {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 : Set (Root S N)} {P : PairData S N} {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))}
  {X Xd Zs : Set (Tor (ellT S.L S.mT))} {ts E : ℝ}

/-- The torus is large against the scale `n`. -/
theorem torus_large (R : MovePair Q ρ 𝓡 P n j Ω X Xd ts E) :
    2 * (S.L ^ n + 2) < SequenceAverages.N0 S := by
  have h1 : S.L ^ n ≤ S.L ^ S.k := Nat.pow_le_pow_right S.Lpos (by have := R.n_lt; omega)
  have h2 : S.L ≤ S.L ^ S.mT := Nat.le_self_pow (by have := S.one_le_mT; omega) _
  have h3 : SequenceAverages.N0 S = 2 * (S.L ^ S.mT * S.L ^ S.k) := by rw [SequenceAverages.N0_eq S, pow_add]
  have h4 : 28 * S.L ^ S.k ≤ S.L ^ S.mT * S.L ^ S.k := Nat.mul_le_mul_right _ (R.L_le.trans h2)
  have h5 : 1 ≤ S.L ^ S.k := Nat.one_le_pow _ _ S.Lpos
  omega

/-- The part of the form on the bonds of `Xd` has the same numbers. -/
theorem fieldBounds_cut (R : MovePair Q ρ 𝓡 P n j Ω X Xd ts E) {Z : Set Torus} (hZ : Z ⊆ Xd) {t : ℝ}
    {H : Forms[S]} (hH : FieldBounds S Z n P.U Q.βd t H) : FieldBounds S Z n P.U Q.βd t (cutForm (bondsSet S Xd) H) :=
  hH.congr R.torus_large fun μ x hx => by
    have h1 : (μ, x) ∈ bondsSet S Xd := ⟨hZ hx.1, hZ hx.2⟩
    simp only [cutForm, ite_eq_left h1]

/-- **The pairs of the step are joined to real pairs within `𝔈_j(X^♮; θρ)`** (`lem:step-pairs`(i)). -/
theorem joined (R : MovePair Q ρ 𝓡 P n j Ω X Xd ts E) {H : Forms[S]} (hH : ∀ ν x, H ν x ∈ G.lieC) {t : ℝ}
    (ht : t ≤ ts) (hF : FieldBounds S Xd n P.U Q.βd t H) :
    PairData.IsJoined Q ρ 𝓡 .strict (P.move hG j Ω X (cutForm (bondsSet S Xd) H) 0) := by
  have h0 : 0 ≤ ρ.ρ₂ n := hF.nonneg.trans (ht.trans R.ts_le_radius)
  obtain ⟨F₀, hF₀⟩ := R.pair
  refine ⟨_, hF₀.move_formedSet R.complexified R.L_le R.M_le R.valid R.separated R.n_lt R.scale R.j_le
    ⟨R.j_le.trans ((Nat.le_succ n).trans_eq R.scale.symm), R.zero, R.anti, R.sequence, R.domain⟩ R.gauges ⟨cutForm_mem hG hH, fun x => (G.lieCSubmodule hG).zero_mem, (R.fieldBounds_cut R.blocks_subset (FieldBounds.restrict_set R.blocks_subset Q.βd_pos.le hF)).mono_h
      (ht.trans R.ts_le_radius), ?_, ?_⟩⟩
  · rw [show sup0On S X (0 : Form0 N (SequenceAverages.N0 S)) = 0 from
      le_antisymm ((supOn_le_iff le_rfl).2 fun x _ => (norm_zero (E := Mat)).le) (supOn_nonneg fun _ => norm_nonneg _), mul_zero]
    exact h0
  · rw [show holder0On S X n P.U Q.βd (0 : Form0 N (SequenceAverages.N0 S)) = 0 from
      le_antisymm ((holderNormOn_le_iff (f := fun _ : Unit => (0 : Form0 N (SequenceAverages.N0 S))) le_rfl).2 fun _ x x' γ _ _ _ _ => by
        simp [Ad]) holderNormOn_nonneg, mul_zero]
    exact h0

/-- **The room near the anchors**: on the set `Zs`, where the form is small with the factor `E ≤ ½`, the pairs of the step leave the room
`⅛θβ2^{-(n-i)}`. -/
theorem hasRoom (R : MovePair Q ρ 𝓡 P n j Ω X Xd ts E) (hE : E ≤ 1 / 2) {H : Forms[S]}
    (hH : ∀ ν x, H ν x ∈ G.lieC) {t : ℝ} (ht : t < ts) (hF : FieldBounds S Zs n P.U Q.βd (t * E) H) (ht0 : 0 ≤ t) :
    (P.move hG j Ω X (cutForm (bondsSet S Xd) H) 0).HasRoom Q ρ n (ρ.θ * ρ.β / 8) Zs := by
  have hv := R.valid
  have hθ0 : 0 ≤ ρ.θ := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hv.half_le
  have hle : t * E ≤ ρ.c * E * ρ.ρ₀ n := by
    have h1 := mul_le_mul_of_nonneg_right (ht.le.trans R.ts_le_radius) R.E_pos.le
    unfold StepRadii.ρ₂ at h1
    linarith only [h1]
  have h0 : 0 ≤ ρ.c * E * ρ.ρ₀ n := (mul_nonneg ht0 R.E_pos.le).trans hle
  obtain ⟨⟨A', K', ψ, p⟩, hP⟩ := R.pair
  have hq := hP.mem.2
  rw [R.scale] at hq
  have hF' : FieldBounds S (X ∩ Zs) n P.U Q.βd (ρ.c * E * ρ.ρ₀ n) (cutForm (bondsSet S Xd) H) :=
    (R.fieldBounds_cut (inter_subset_left.trans R.blocks_subset) (FieldBounds.restrict_set inter_subset_right Q.βd_pos.le hF)).mono_h hle
  have hstep : (13 + 3 * (1024 * N)) * ρ.CJ * ρ.Cα * (ρ.c * E) ≤ ρ.θ * ρ.β / 4 - ρ.θ * ρ.β / 8 := by
    have h1 := mul_le_mul_of_nonneg_left hE (le_trans (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (zero_le_one.trans hv.one_le_CJ)) (zero_le_one.trans hv.one_le_Cα)) hv.c_nonneg) le_rfl :
        0 ≤ (13 + 3 * (1024 * (N : ℝ))) * ρ.CJ * ρ.Cα * ρ.c)
    linarith only [h1, hv.step]
  exact ⟨_, _, _, _, explicitConditions_step hG R.complexified Q R.L_le R.M_le (Nat.le_of_succ_le R.n_lt) R.j_le R.separated.zero R.zero
    (fun i hi => R.separated.sep i (by have := R.scale; omega)) R.sequence (inter_subset_left.trans R.domain) hv.half_le hv.lt_one.le
    hv.β_nonneg hv.β_le hv.ρ₀_nonneg hv.ρ₁_nonneg hv.growth₀ hv.growth₁ (div_nonneg (mul_nonneg hθ0 hv.β_nonneg) (by norm_num))
    hv.one_le_CJ hv.one_le_Cα (mul_nonneg hv.c_nonneg R.E_pos.le) hv.ρ₀_le hstep hv.small hq (cutForm_mem hG hH) hF'
    (fun x => (G.lieCSubmodule hG).zero_mem)
    (by rw [show sup0On S (X ∩ Zs) (0 : Form0 N (SequenceAverages.N0 S)) = 0 from le_antisymm ((supOn_le_iff le_rfl).2 fun x _ =>
          (norm_zero (E := Mat)).le) (supOn_nonneg fun _ => norm_nonneg _), mul_zero]; exact h0)
    (by rw [show holder0On S (X ∩ Zs) n P.U Q.βd (0 : Form0 N (SequenceAverages.N0 S)) = 0 from
          le_antisymm ((holderNormOn_le_iff (f := fun _ : Unit => (0 : Form0 N (SequenceAverages.N0 S))) le_rfl).2 fun _ x x' γ _ _ _ _ =>
            by simp [Ad]) holderNormOn_nonneg, mul_zero]; exact h0)⟩

/-- **The anchor condition of the pairs of the step**, with a quarter of the number `θ^mv_m4^{-(n-m)}`. -/
theorem anchorMove (R : MovePair Q ρ 𝓡 P n j Ω X Xd ts E) {m : ℕ} (hm : m ≤ n) {Za : Set Torus}
    (hZa : ∀ z ∈ Za, ∀ w ∈ X, dist w z ≤ 2 * a0 S → w ∈ Zs) {θmv : ℝ} (hθ : 8 * (ts * E) * (4 / S.L) ^ (n - m) ≤ θmv) {H : Forms[S]} {t : ℝ}
    (ht : t < ts) (ht0 : 0 ≤ t) (hF : FieldBounds S Zs n P.U Q.βd (t * E) H) :
    AnchorMove S m X Za P.U (cutForm (bondsSet S Xd) H) (1 / 4 * (θmv * 4⁻¹ ^ (n - m))) := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have ha := a0_pos S
  have hsm := Lattices.sp_pos (k := S.k) S.Lpos m
  have hsn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hF' : FieldBounds S (X ∩ Zs) m P.U Q.βd (sp S.L S.k m / sp S.L S.k n * (t * E)) (cutForm (bondsSet S Xd) H) :=
    (R.fieldBounds_cut (inter_subset_left.trans R.blocks_subset) (FieldBounds.restrict_set inter_subset_right Q.βd_pos.le hF)).scale hm Q.βd_pos.le
  have hnum : 2 * (sp S.L S.k m / sp S.L S.k n * (t * E)) ≤ 1 / 4 * (θmv * 4⁻¹ ^ (n - m)) := by
    have e : sp S.L S.k m / sp S.L S.k n = ((S.L : ℝ) ^ (n - m))⁻¹ := by
      have h1 : sp S.L S.k n = sp S.L S.k m * (S.L : ℝ) ^ (n - m) := by
        simp only [sp]
        rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hm]
      rw [h1, div_mul_cancel_left₀ hsm.ne']
    have h1 := mul_le_mul_of_nonneg_right hθ (by positivity : (0 : ℝ) ≤ 4⁻¹ ^ (n - m))
    have h2 : (4 / (S.L : ℝ)) ^ (n - m) * 4⁻¹ ^ (n - m) = ((S.L : ℝ) ^ (n - m))⁻¹ := by
      rw [← mul_pow, ← inv_pow]; congr 1; field_simp
    rw [mul_assoc, h2] at h1
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.le R.E_pos.le) (inv_nonneg.2 (pow_nonneg hL.le (n - m)))
    rw [e]
    linarith only [h1, h3]
  have h0 : 0 ≤ sp S.L S.k m / sp S.L S.k n * (t * E) := mul_nonneg (div_pos hsm hsn).le (mul_nonneg ht0 R.E_pos.le)
  have hin : ∀ z, S.ef z ∈ Za → ∀ w, w ∈ fineSet S X → dist (S.ef w) (S.ef z) ≤ 2 * a0 S → w ∈ fineSet S (X ∩ Zs) :=
    fun z hz w hw hd => Set.mem_preimage.2 (Set.mem_inter (Set.mem_preimage.1 hw) (hZa (S.ef z) hz (S.ef w) hw hd))
  have h0' : ∀ z, dist (S.ef z) (S.ef z) ≤ 2 * a0 S := fun z => by rw [dist_self]; linarith only [ha]
  have h1' : ∀ z μ, dist (S.ef (z + unit _ μ)) (S.ef z) ≤ 2 * a0 S := fun z μ => by
    linarith only [WalkFamilies.dist_ef_add_unit z μ, ha]
  have hb : ∀ μ z, S.ef z ∈ Za → (μ, z) ∈ bondsSet S X → sp S.L S.k m * ‖cutForm (bondsSet S Xd) H μ z‖ ≤
      sp S.L S.k m / sp S.L S.k n * (t * E) := fun μ z hz hX => by
    have h1 : z ∈ bondsOf (fineSet S (X ∩ Zs)) μ := ⟨hin z hz z hX.1 (h0' z), hin z hz _ hX.2 (h1' z μ)⟩
    exact (mul_le_mul_of_nonneg_left (norm_le_sup1On S _ h1) hsm.le).trans hF'.sup
  have hn1 : sp S.L S.k m / sp S.L S.k n * (t * E) ≤ 1 / 4 * (θmv * 4⁻¹ ^ (n - m)) := by linarith only [hnum, h0]
  have hgrad : ∀ μ ν z, PlaqIn (fineSet S (X ∩ Zs)) μ ν z →
      ‖Transports.gradU (aC S) P.U (cutForm (bondsSet S Xd) H) (μ, ν) z‖ ≤ supGradOn S (X ∩ Zs) P.U (cutForm (bondsSet S Xd) H) :=
    fun μ ν z hz => le_supOn (P := fun q : Fin 4 × Fin 4 × Fine[S] => PlaqIn (fineSet S (X ∩ Zs)) q.1 q.2.1 q.2.2)
      (f := fun q => ‖Transports.gradU (aC S) P.U (cutForm (bondsSet S Xd) H) (q.1, q.2.1) q.2.2‖) (a := (μ, ν, z)) hz
  have hplaq : ∀ μ ν z, S.ef z ∈ Za → PlaqIn (fineSet S X) μ ν z → sp S.L S.k m * ‖cutForm (bondsSet S Xd) H ν z‖ +
      sp S.L S.k m ^ 2 * ‖Transports.gradU (aC S) P.U (cutForm (bondsSet S Xd) H) (μ, ν) z‖ ≤ 1 / 4 * (θmv * 4⁻¹ ^ (n - m)) := by
    intro μ ν z hz ⟨p1, p2, p3, p4⟩
    have hbd : (ν, z) ∈ bondsSet S X := ⟨p1, p3⟩
    have hP' : PlaqIn (fineSet S (X ∩ Zs)) μ ν z :=
      ⟨hin z hz z p1 (h0' z), hin z hz _ p2 (h1' z μ), hin z hz _ p3 (h1' z ν), hin z hz _ p4 (WalkFamilies.dist_ef_add_two S z μ ν)⟩
    have h3 := (mul_le_mul_of_nonneg_left (hgrad μ ν z hP') (sq_nonneg (sp S.L S.k m))).trans hF'.grad
    linarith only [hb ν z hz hbd, h3, hnum]
  exact { bond := fun μ z hz hX => (hb μ z hz hX).trans hn1, plaq := hplaq }

end MovePair

section Moved

variable {hG : G.LieInput} {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X Xd : Set (Tor (ellT S.L S.mT))}
  {U₀ : Config N (SequenceAverages.N0 S)} {A D : Form1 N (SequenceAverages.N0 S)}

/-- The second entry of the moved pair is the current of the moved configuration plus `D`, if this holds before the move. -/
theorem PairData.move_J_eq (P : PairData S N) (hJ : P.J = CoreLean.current (aC S) hG P.Ub + D) (𝔄 : Forms[S]) :
    (P.move hG j Ω X 𝔄 0).J = CoreLean.current (aC S) hG (expMul (aC S) 𝔄 P.Ub) + D := by
  funext μ x
  show movedSecond S hG P.Ub P.J 𝔄 0 μ x = _
  rw [CoreLean.WilsonLoop.movedSecond_eq, hJ]
  have e : D0 (aC S) P.Ub (0 : Form0 N (SequenceAverages.N0 S)) μ x = 0 := by simp [D0, Dfw, Ad]
  rw [e]
  simp only [Pi.add_apply]
  abel

/-- The pair of the moved arguments of a term is the restriction of the moved pair. -/
theorem PairData.boundaryTriple_fst (P : PairData S N) (hU : P.Ub = moveC U₀ (aC S • A)) (hJ : P.J = CoreLean.current (aC S) hG P.Ub + D) {Y : Finset Fine[S]}
    {Sb : ℕ → Set (Fin 4 × Fine[S])} {r : Fine[S] → GLN} {h : Fin j → Forms[S]} {H : Forms[S]} (hH : ∀ ν x, H ν x ∈ G.lieC) :
    (boundaryTriple (S := oldSeq S n) hG U₀ A D (bondsSet S Xd) Y Sb r h H).1 =
      pairRestrict Y ((P.move hG j Ω X (cutForm (bondsSet S Xd) H) 0).Ub, (P.move hG j Ω X (cutForm (bondsSet S Xd) H) 0).J) := by
  have e1 : moveForm hG (oldSeq S n) (bondsSet S Xd) H = cutForm (bondsSet S Xd) H := moveForm_of_mem (S := oldSeq S n) hH
  have e2 : (P.move hG j Ω X (cutForm (bondsSet S Xd) H) 0).Ub = moveC (moveC U₀ (aC S • A)) (aC S • cutForm (bondsSet S Xd) H) := by
    show MovedPlaquette.move P.Ub _ (a0 S) = _
    rw [hU]
    rfl
  have e3 : (P.move hG j Ω X (cutForm (bondsSet S Xd) H) 0).J =
      CoreLean.current (aC S) hG (moveC (moveC U₀ (aC S • A)) (aC S • cutForm (bondsSet S Xd) H)) + D := by
    have e4 : expMul (aC S) (cutForm (bondsSet S Xd) H) P.Ub = moveC (moveC U₀ (aC S • A)) (aC S • cutForm (bondsSet S Xd) H) := by
      rw [hU]
      funext μ x
      simp only [expMul, moveC, Pi.smul_apply, mul_smul]
    rw [← e4]
    exact P.move_J_eq hJ _
  rw [e2, e3, ← e1]
  rfl

/-- **The rotation of the moved arguments at an anchor**: the anchor `y` lies in a block of the scale `m ≤ n` in the set `Zs`, on which the form has numbers at most `tE`;
a rotation within `37ϑ/64` of the identity at `y` stays within `ϑ` of it. -/
theorem anchorBound_of_fieldBounds {h₀ : ℕ} {c C α : ℝ} (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n)) {𝔅 : Set (BPt (oldSeq S n))} {Zs : Set (Tor (ellT S.L S.mT))}
    {H : Forms[S]} (hs : SmallMove G (oldSeq S n) c U₀ A (cutForm (bondsSet S Xd) H) α 𝔅) {Y : Finset Fine[S]} {y : Fine[S]} (hy : y ∈ Y)
    (hyB : y ∈ blockSet (oldSeq S n) 𝔅) {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n)
    (hblock : ∃ p : BPt (oldSeq S n), p.val.1 = m ∧ (oldSeq S n).ef y ∈ (oldSeq S n).Δy p.val ∧
      ∀ z : Site (SequenceAverages.N0 S), S.ef z ∈ (oldSeq S n).Δy p.val → z ∈ fineSet S Zs)
    {V : Cfg[S]} {β t ts E : ℝ} (hβ : 0 ≤ β) (ht0 : 0 ≤ t) (ht : t < ts) (hts : ts ≤ c) (hE : 0 ≤ E) (hE1 : E ≤ 1) (h2 : FieldBounds S Zs n V β (t * E) H) {ϑ : ℝ}
    (hϑ : ϑ ≤ 1) (hϑ' : 4 * (C * (ts * E / (S.L : ℝ) ^ (n - m))) ≤ ϑ) {r : Fine[S] → GLN} (hr : AnchorBound (r y) (37 / 64 * ϑ)) :
    AnchorBound (moveRotation (oldSeq S n) U₀ A (cutForm (bondsSet S Xd) H) Y r y) ϑ := by
  have htE := mul_nonneg ht0 hE
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  obtain ⟨p, hp, hyp, hZ⟩ := hblock
  have h2' : FieldBounds S (Xd ∩ Zs) n V β (t * E) H := FieldBounds.restrict_set inter_subset_right hβ h2
  refine anchorBound_moveRotation K hSq hs hy (mem_of_mem_blockSet hyB hyp) (t := t * E / (S.L : ℝ) ^ (n - m)) (by rw [hp]; exact hm1) hyp (by positivity)
    ((div_le_self htE (one_le_pow₀ hL1)).trans ((mul_le_of_le_one_right ht0 hE1).trans (ht.le.trans hts)))
    (fun ν z h0 h1 => ?_) hϑ ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ht.le hE) (by positivity)) K.C_pos.le) (by norm_num)).trans hϑ') hr
  rw [hp]
  exact sp_mul_cutForm_le (W := bondsSet S Xd) h2' htE hm fun hb => ⟨⟨hb.1, hZ z h0⟩, ⟨hb.2, hZ _ h1⟩⟩

end Moved

namespace BoundaryRead

variable {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 : Set (Root S N)} {h₀ : ℕ} {c C : ℝ} {K : MoveConst G h₀ c C}
  {P : PairData S N} {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X Xd Zs : Set (Tor (ellT S.L S.mT))}
  {U₀ : Config N (SequenceAverages.N0 S)} {A D : Form1 N (SequenceAverages.N0 S)} {α : ℝ} {𝔅 : Set (BPt (oldSeq S n))} {ts E : ℝ} {rb : BoundaryRadii}
  {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S))} {Y : Finset (Site (SequenceAverages.N0 S))}
  {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))} {r : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {h : Fin j → Form1 N (SequenceAverages.N0 S)}

/-! ### The functions of the terms -/

/-- The second entry of the moved pair is the current of the moved configuration plus `D`. -/
theorem movedSecond_eq (R : BoundaryRead Q ρ 𝓡 K P n j Ω X Xd Zs U₀ A D α 𝔅 ts E rb Ωb Y Sb r h) (𝔄 : Forms[S]) :
    (P.move hG j Ω X 𝔄 0).J = CoreLean.current (aC S) hG (expMul (aC S) 𝔄 P.Ub) + D := P.move_J_eq R.current 𝔄

/-- The pair which a term reads is the restriction of the moved pair, with its current. -/
theorem pairRestrict_move (R : BoundaryRead Q ρ 𝓡 K P n j Ω X Xd Zs U₀ A D α 𝔅 ts E rb Ωb Y Sb r h) {H : Forms[S]}
    (hH : ∀ ν x, H ν x ∈ G.lieC) : (boundaryTriple (S := oldSeq S n) hG U₀ A D (bondsSet S Xd) Y Sb r h H).1 =
      pairRestrict Y ((P.move hG j Ω X (cutForm (bondsSet S Xd) H) 0).Ub, (P.move hG j Ω X (cutForm (bondsSet S Xd) H) 0).J) :=
  P.boundaryTriple_fst R.config R.current hH

/-- What the step gives at a form: the move is small, the pair lies in `𝔈_j(X^♮; θρ)`, and the rotation and the boundary field are those
of a term at scale `j`. -/
theorem reads (R : BoundaryRead Q ρ 𝓡 K P n j Ω X Xd Zs U₀ A D α 𝔅 ts E rb Ωb Y Sb r h) {H : Forms[S]} (hH : ∀ ν x, H ν x ∈ G.lieC) {t : ℝ}
    (ht : t < ts) (h1 : FieldBounds S Xd n P.U Q.βd t H) (h2 : FieldBounds S Zs n P.U Q.βd (t * E) H) :
    SmallMove G (oldSeq S n) c U₀ A (cutForm (bondsSet S Xd) H) α 𝔅 ∧
      IsRotation (n := SequenceAverages.N0 S) G Ωb rb j Y (boundaryTriple (S := oldSeq S n) hG U₀ A D (bondsSet S Xd) Y Sb r h H).2.1 ∧
        IsBoundaryField (n := SequenceAverages.N0 S) G rb j Sb (boundaryTriple (S := oldSeq S n) hG U₀ A D (bondsSet S Xd) Y Sb r h H).2.2 := by
  have e1 : moveForm hG (oldSeq S n) (bondsSet S Xd) H = cutForm (bondsSet S Xd) H := moveForm_of_mem (S := oldSeq S n) hH
  have h3 := rotation_field_of_fieldBounds K R.seq R.base (W := bondsSet S Xd) (fun b hb => hb) R.ts_le R.E_pos.le R.E_le hH ht h1 h2
    R.j_le R.radii R.field_le R.domains R.support_blocks R.blocks R.rotation_le R.move_le (by norm_num) R.rotation R.boundary
  show _ ∧ IsRotation (n := SequenceAverages.N0 S) G Ωb rb j Y
      (moveRotation (oldSeq S n) U₀ A (moveForm hG (oldSeq S n) (bondsSet S Xd) H) Y r) ∧
    IsBoundaryField (n := SequenceAverages.N0 S) G rb j Sb
      (moveField (oldSeq S n) U₀ A (moveForm hG (oldSeq S n) (bondsSet S Xd) H) Sb h)
  rw [e1]
  exact h3

/-- The hypotheses on the boundary field in the form in which the holomorphy of the move uses them. -/
theorem boundary_small (R : BoundaryRead Q ρ 𝓡 K P n j Ω X Xd Zs U₀ A D α 𝔅 ts E rb Ωb Y Sb r h) (i : Fin j) (μ : Fin 4) (x : Fine[S])
    (hx : (μ, x) ∈ Sb (i + 1)) :
    (∃ p₁ p₂ : BPt (oldSeq S n), MoveBlocks (oldSeq S n) U₀ α 𝔅 i p₁ p₂ μ (crd (oldSeq S n) i ((oldSeq S n).ef x))) ∧
      h i μ x ∈ G.lieC ∧ ‖h i μ x‖ ≤ 1 / 16 := by
  obtain ⟨p₁, p₂, h1, -⟩ := R.blocks i μ x hx
  obtain ⟨h2, h3⟩ := R.boundary i μ x hx
  refine ⟨⟨p₁, p₂, h1⟩, h2, h3.le.trans ?_⟩
  have h4 : (2⁻¹ : ℝ) ^ (n + 1 - ((i : ℕ) + 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h5 : 0 < rb.field (i + 1) * (1 + 1 * 2⁻¹ ^ (n + 1 - ((i : ℕ) + 1))) / 2 := (norm_nonneg _).trans_lt h3
  have h6 : (0 : ℝ) < 1 + 1 * 2⁻¹ ^ (n + 1 - ((i : ℕ) + 1)) := by positivity
  have h7 : 0 < rb.field (i + 1) := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) h6.le
    linarith only [this, h5]
  have h8 := mul_le_mul_of_nonneg_left h4 h7.le
  linarith only [h8, R.field_le (i + 1)]

variable {π : CubeGrid (SequenceAverages.N0 (oldSeq S n))} {Par : Type*} {B : BoundaryFamily N π j Par}
  {𝔘 : (Xc : Finset π.Idx) → Set (PairOn N (B.support Xc))} {geo : BoundaryGeometry π}
  {Sg : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 (oldSeq S n)))}

/-- **`cor:boundary-membership`** for a boundary term `(j, X)` which does not depend on pending variables: if the domain of the term
contains the pairs of `𝔈_j(X^♮; θρ)` at every rotation and every boundary field, the function `Φ_𝐁` of the term is holomorphic and bounded
by `B₀e^{-κd_j(X)}` at the forms of the step. -/
theorem guardedFam {Xc : Finset π.Idx} (R : BoundaryRead Q ρ 𝓡 K P n j Ω X Xd Zs U₀ A D α 𝔅 ts E rb Ωb (B.support Xc)
      (geo.boundaryBondsIn Sg (B.support Xc)) r h) {𝒟 : Set (Finset π.Idx)}
    {adm : Finset π.Idx → Set (Site (SequenceAverages.N0 (oldSeq S n)) → GLN)} {B₀ κ : ℝ}
    (hB : B.IsBounded G 𝒟 𝔘 Ωb rb geo Sg adm B₀ κ) (hX : Xc ∈ 𝒟) (F : ScaleForms N (SequenceAverages.N0 (oldSeq S n))) (p : Par)
    (hcont : ∀ P' : PairData S N, PairData.IsJoined Q ρ 𝓡 .strict P' → P'.j = j → P'.Ω = Ω → P'.X = X →
      ∀ (r' : Site (SequenceAverages.N0 (oldSeq S n)) → GLN) (h' : Fin j → Form1 N (SequenceAverages.N0 (oldSeq S n))),
        IsRotation G Ωb rb j (B.support Xc) r' → IsBoundaryField G rb j (geo.boundaryBondsIn Sg (B.support Xc)) h' →
          (pairRestrict (B.support Xc) (P'.Ub, P'.J), r', h') ∈ B.domain Xc F p) :
    GuardedFam hG S Xd Zs n Q.βd P.U ts E (boundaryMoveFn (S := oldSeq S n) hG B Xc F p U₀ A D (bondsSet S Xd)
      (geo.boundaryBondsIn Sg (B.support Xc)) r h) (B₀ * Real.exp (-κ * π.linSize Xc)) :=
  guardedFam_boundaryMoveFn K R.seq hG R.complexified hB hX R.support_blocks F p R.current_mem R.rotation_mem R.boundary_small R.E_pos fun H hH t ht h1 h2 => by
    obtain ⟨h3, h4, h5⟩ := R.reads hH ht h1 h2
    refine ⟨h3, ?_⟩
    have h6 := hcont _ (R.joined hH ht.le h1) rfl rfl rfl _ _ h4 h5
    have e := R.pairRestrict_move hH
    revert h4 h5 h6 e
    generalize boundaryTriple (S := oldSeq S n) hG U₀ A D (bondsSet S Xd) (B.support Xc) (geo.boundaryBondsIn Sg (B.support Xc)) r h H = T
    intro h4 h5 h6 e
    exact (Prod.ext e rfl : T = (_, T.2)) ▸ h6

/-- **A real point**: a real pair of `𝔈_j(X; θρ)` with the gauge field `V` which lies in a domain, with a rotation and a boundary
field. -/
def RealPoint (Q : PairSetting hG S) (ρ : StepRadii) (𝓡 : Set (Root S N)) (j : ℕ) (Ω : ℕ → Set (Tor (ellT S.L S.mT)))
    (X : Set (Tor (ellT S.L S.mT))) (Y : Finset (Site (SequenceAverages.N0 S))) (V : Config N (SequenceAverages.N0 S))
    (Dom : Set (PairOn N Y × (Site (SequenceAverages.N0 S) → GLN) × (Fin j → Form1 N (SequenceAverages.N0 S)))) : Prop :=
  ∃ P₀ : PairData S N, PairData.IsJoined Q ρ 𝓡 .strict P₀ ∧ P₀.j = j ∧ P₀.Ω = Ω ∧ P₀.X = X ∧ P₀.U = V ∧
    (∀ μ x, P₀.Ub μ x ∈ G.carrier ∧ P₀.J μ x ∈ G.lie) ∧ ∃ r₀ h₀, (pairRestrict Y (P₀.Ub, P₀.J), r₀, h₀) ∈ Dom

/-- **The families along which two values of a relic term are compared** (`def:other-terms`(iii)): the pairs of the family belong to
`𝔈_j(X; θρ)` and have one gauge field `V`, and a real pair of this set with the gauge field `V`, their real point, lies in the domain
`Dom` of the term, with a rotation and a boundary field. -/
def EvalFamily (Q : PairSetting hG S) (ρ : StepRadii) (𝓡 : Set (Root S N)) (j : ℕ) (Ω : ℕ → Set (Tor (ellT S.L S.mT)))
    (X : Set (Tor (ellT S.L S.mT))) (Y : Finset (Site (SequenceAverages.N0 S)))
    (Dom : Set (PairOn N Y × (Site (SequenceAverages.N0 S) → GLN) × (Fin j → Form1 N (SequenceAverages.N0 S))))
    (φ : PolydiscFamily (PairOn N Y × (Site (SequenceAverages.N0 S) → GLN) × (Fin j → Form1 N (SequenceAverages.N0 S)))) : Prop :=
  ∃ V : Config N (SequenceAverages.N0 S),
    (∀ s ∈ φ.domain, ∃ P' : PairData S N, PairData.IsJoined Q ρ 𝓡 .strict P' ∧ P'.j = j ∧ P'.Ω = Ω ∧ P'.X = X ∧ P'.U = V ∧
      (φ.toFun s).1 = pairRestrict Y (P'.Ub, P'.J)) ∧ RealPoint Q ρ 𝓡 j Ω X Y V Dom

/-- **What a term with anchors reads.** The term depends on the pending variables of the relic regions `i : I`. The region `i` has the index
`m i ≤ n`; its anchors lie in the support and in blocks of the scale `m i` in the set `Zs`, and the rotations for the term are within `ϑ i` of the identity at them. The domain of the term is supposed to contain only the
pairs of the step which leave the room `⅛θβ2^{-(n-l)}` on the layers `l` of `Zs` and satisfy the anchor condition of every region. -/
structure IsAnchored {Xc : Finset π.Idx} (_ : BoundaryRead Q ρ 𝓡 K P n j Ω X Xd Zs U₀ A D α 𝔅 ts E rb Ωb (B.support Xc)
      (geo.boundaryBondsIn Sg (B.support Xc)) r h) (F : ScaleForms N (SequenceAverages.N0 (oldSeq S n))) (p : Par)
    {I : Type*} (anchors : I → Finset (Site (SequenceAverages.N0 (oldSeq S n)))) (m : I → ℕ) (Za : I → Set (Tor (ellT S.L S.mT))) (θmv ϑ : I → ℝ) :
    Prop where
  E_le_half : E ≤ 1 / 2
  one_le : ∀ i, 1 ≤ m i
  le : ∀ i, m i ≤ n
  near : ∀ i, ∀ z ∈ Za i, ∀ w ∈ X, dist w z ≤ 2 * a0 S → w ∈ Zs
  move_le : ∀ i, 8 * (ts * E) * (4 / S.L) ^ (n - m i) ≤ θmv i
  anchor_mem : ∀ i, ∀ y ∈ anchors i, y ∈ B.support Xc
  block : ∀ i, ∀ y ∈ anchors i, ∃ p : BPt (oldSeq S n), p.val.1 = m i ∧ (oldSeq S n).ef y ∈ (oldSeq S n).Δy p.val ∧
    ∀ z : Site (SequenceAverages.N0 S), S.ef z ∈ (oldSeq S n).Δy p.val → z ∈ fineSet S Zs
  rotation_le_one : ∀ i, ϑ i ≤ 1
  rotation_le : ∀ i, 4 * (C * (ts * E / (S.L : ℝ) ^ (n - m i))) ≤ ϑ i
  rotation : ∀ i, ∀ y ∈ anchors i, AnchorBound (r y) (4 / 7 * ϑ i)
  contains : ∀ 𝔄 : Form1 N (SequenceAverages.N0 S), PairData.IsJoined Q ρ 𝓡 .strict (P.move hG j Ω X 𝔄 0) →
    (P.move hG j Ω X 𝔄 0).HasRoom Q ρ n (ρ.θ * ρ.β / 8) Zs → (∀ i, AnchorMove S (m i) X (Za i) P.U 𝔄 (θmv i * 4⁻¹ ^ (n - m i))) →
    ∀ (r' : Site (SequenceAverages.N0 (oldSeq S n)) → GLN) (h' : Fin j → Form1 N (SequenceAverages.N0 (oldSeq S n))),
      IsRotation G Ωb rb j (B.support Xc) r' → (∀ i, ∀ y ∈ anchors i, AnchorBound (r' y) (ϑ i)) →
        IsBoundaryField G rb j (geo.boundaryBondsIn Sg (B.support Xc)) h' →
          (pairRestrict (B.support Xc) ((P.move hG j Ω X 𝔄 0).Ub, (P.move hG j Ω X 𝔄 0).J), r', h') ∈ B.domain Xc F p

/-- The arguments of a term with anchors lie in its domain. -/
theorem IsAnchored.mem_domain {Xc : Finset π.Idx} {R : BoundaryRead Q ρ 𝓡 K P n j Ω X Xd Zs U₀ A D α 𝔅 ts E rb Ωb (B.support Xc)
      (geo.boundaryBondsIn Sg (B.support Xc)) r h} {F : ScaleForms N (SequenceAverages.N0 (oldSeq S n))} {p : Par}
    {I : Type*} {anchors : I → Finset (Site (SequenceAverages.N0 (oldSeq S n)))} {m : I → ℕ} {Za : I → Set (Tor (ellT S.L S.mT))} {θmv ϑ : I → ℝ}
    (hA : IsAnchored R F p anchors m Za θmv ϑ) {H : Forms[S]} (hH : ∀ ν x, H ν x ∈ G.lieC) {t : ℝ} (ht : t < ts)
    (h1 : FieldBounds S Xd n P.U Q.βd t H) (h2 : FieldBounds S Zs n P.U Q.βd (t * E) H) :
    SmallMove G (oldSeq S n) c U₀ A (cutForm (bondsSet S Xd) H) α 𝔅 ∧ boundaryTriple (S := oldSeq S n) hG U₀ A D (bondsSet S Xd)
      (B.support Xc) (geo.boundaryBondsIn Sg (B.support Xc)) r h H ∈ B.domain Xc F p := by
  obtain ⟨h3, h4, h5⟩ := R.reads hH ht h1 h2
  have ht0 := h1.nonneg
  refine ⟨h3, ?_⟩
  have hθ0 : ∀ i, 0 ≤ θmv i * 4⁻¹ ^ (n - m i) := fun i => mul_nonneg (le_trans (mul_nonneg (mul_nonneg (by norm_num)
    (mul_nonneg (ht0.trans ht.le) R.E_pos.le)) (by positivity)) (hA.move_le i)) (by positivity)
  have ham := fun i => R.anchorMove (hA.le i) (hA.near i) (hA.move_le i) ht ht0 h2
  have hanch : ∀ i, ∀ y ∈ anchors i, AnchorBound (moveRotation (oldSeq S n) U₀ A (cutForm (bondsSet S Xd) H) (B.support Xc) r y) (ϑ i) := by
    intro i y hy
    exact anchorBound_of_fieldBounds K R.seq h3 (hA.anchor_mem i y hy) (R.support_blocks y (hA.anchor_mem i y hy)) (hA.one_le i) (hA.le i) (hA.block i y hy) Q.βd_pos.le ht0 ht
      R.ts_le R.E_pos.le R.E_le h2 (hA.rotation_le_one i) (hA.rotation_le i)
      ((hA.rotation i y hy).mono (by linarith only [(norm_nonneg _).trans (hA.rotation i y hy).1]))
  have e1 : moveForm hG (oldSeq S n) (bondsSet S Xd) H = cutForm (bondsSet S Xd) H := moveForm_of_mem (S := oldSeq S n) hH
  have hanch' : ∀ i, ∀ y ∈ anchors i, AnchorBound ((boundaryTriple (S := oldSeq S n) hG U₀ A D (bondsSet S Xd)
      (B.support Xc) (geo.boundaryBondsIn Sg (B.support Xc)) r h H).2.1 y) (ϑ i) := fun i y hy => by
    show AnchorBound (moveRotation (oldSeq S n) U₀ A (moveForm hG (oldSeq S n) (bondsSet S Xd) H) (B.support Xc) r y) (ϑ i)
    rw [e1]
    exact hanch i y hy
  have h6 := hA.contains _ (R.joined hH ht.le h1) (R.hasRoom hA.E_le_half hH ht h2 ht0)
    (fun i => ⟨fun μ z hz hb => ((ham i).bond μ z hz hb).trans (by linarith only [hθ0 i]),
      fun μ ν z hz hP => ((ham i).plaq μ ν z hz hP).trans (by linarith only [hθ0 i])⟩) _ _ h4 hanch' h5
  have e := R.pairRestrict_move hH
  revert h6 e
  generalize boundaryTriple (S := oldSeq S n) hG U₀ A D (bondsSet S Xd) (B.support Xc) (geo.boundaryBondsIn Sg (B.support Xc)) r h H = T
  intro h6 e
  exact (Prod.ext e rfl : T = (_, T.2)) ▸ h6

/-- **`cor:boundary-membership`** for a boundary term which depends on the pending variables of relic regions. -/
theorem guardedFam_anchored {Xc : Finset π.Idx} (R : BoundaryRead Q ρ 𝓡 K P n j Ω X Xd Zs U₀ A D α 𝔅 ts E rb Ωb (B.support Xc)
      (geo.boundaryBondsIn Sg (B.support Xc)) r h) {𝒟 : Set (Finset π.Idx)}
    {adm : Finset π.Idx → Set (Site (SequenceAverages.N0 (oldSeq S n)) → GLN)} {B₀ κ : ℝ}
    (hB : B.IsBounded G 𝒟 𝔘 Ωb rb geo Sg adm B₀ κ) (hX : Xc ∈ 𝒟) (F : ScaleForms N (SequenceAverages.N0 (oldSeq S n))) (p : Par)
    {I : Type*} {anchors : I → Finset (Site (SequenceAverages.N0 (oldSeq S n)))} {m : I → ℕ} {Za : I → Set (Tor (ellT S.L S.mT))} {θmv ϑ : I → ℝ}
    (hA : IsAnchored R F p anchors m Za θmv ϑ) :
    GuardedFam hG S Xd Zs n Q.βd P.U ts E (boundaryMoveFn (S := oldSeq S n) hG B Xc F p U₀ A D (bondsSet S Xd)
      (geo.boundaryBondsIn Sg (B.support Xc)) r h) (B₀ * Real.exp (-κ * π.linSize Xc)) :=
  guardedFam_boundaryMoveFn K R.seq hG R.complexified hB hX R.support_blocks F p R.current_mem R.rotation_mem R.boundary_small R.E_pos fun _ hH _ ht h1 h2 =>
    hA.mem_domain hH ht h1 h2

/-- The pair of a real base, moved by the zero form, is a real point for a term with anchors: the case of the background. -/
theorem IsAnchored.realPoint {Xc : Finset π.Idx} {R : BoundaryRead Q ρ 𝓡 K P n j Ω X Xd Zs U₀ A D α 𝔅 ts E rb Ωb (B.support Xc)
      (geo.boundaryBondsIn Sg (B.support Xc)) r h} {F : ScaleForms N (SequenceAverages.N0 (oldSeq S n))} {p : Par}
    {I : Type*} {anchors : I → Finset (Site (SequenceAverages.N0 (oldSeq S n)))} {m : I → ℕ} {Za : I → Set (Tor (ellT S.L S.mT))} {θmv ϑ : I → ℝ}
    (hA : IsAnchored R F p anchors m Za θmv ϑ) (hts : 0 < ts) (hreal : ∀ μ x, P.Ub μ x ∈ G.carrier) (hD : ∀ μ x, D μ x ∈ G.lie) :
    RealPoint Q ρ 𝓡 j Ω X (B.support Xc) P.U (B.domain Xc F p) := by
  have h0 : ∀ ν x, (0 : Forms[S]) ν x ∈ G.lieC := fun _ _ => (G.lieCSubmodule hG).zero_mem
  have hc : cutForm (bondsSet S Xd) (0 : Forms[S]) = 0 := by
    funext μ x
    simp [cutForm]
  have hF : ∀ Z' : Set Torus, FieldBounds S Z' n P.U Q.βd 0 (0 : Forms[S]) := fun Z' => FieldBounds.zero_form S Z' n P.U Q.βd
  have h1 := (hA.mem_domain h0 hts (hF Xd) ((hF Zs).mono_h (zero_mul E).ge)).2
  have e := R.pairRestrict_move h0
  have h2 := R.joined h0 hts.le (hF Xd)
  rw [hc] at e h2
  have hU : ∀ μ x, (P.move hG j Ω X 0 0).Ub μ x = P.Ub μ x := fun μ x => by
    show MovedPlaquette.move P.Ub 0 (a0 S) μ x = _
    simp [MovedPlaquette.move, expU_zero]
  have hJ : (P.move hG j Ω X 0 0).J = CoreLean.current (aC S) hG P.Ub + D := by
    rw [R.movedSecond_eq]
    congr 2
    funext μ x
    simp [expMul, expU_zero]
  refine ⟨_, h2, rfl, rfl, rfl, rfl, fun μ x => ⟨by rw [hU]; exact hreal _ _, ?_⟩, ?_⟩
  · rw [hJ]
    exact hG.add_mem _ (current_mem_lie hG (a0 S) hreal _ _) _ (hD _ _)
  · revert h1 e
    generalize boundaryTriple (S := oldSeq S n) hG U₀ A D (bondsSet S Xd) (B.support Xc) (geo.boundaryBondsIn Sg (B.support Xc)) r h
      (0 : Forms[S]) = T
    intro h1 e
    exact ⟨T.2.1, T.2.2, (Prod.ext e rfl : T = (_, T.2)) ▸ h1⟩

/-- **`cor:boundary-membership`** for a relic term which depends on the pending variables of its region: the function `Φ_𝐁 - Φ_𝐁(0)` is
holomorphic and bounded by `B₀𝒩`, if the real point of the pair lies in the domain of the term (`IsAnchored.realPoint` for the
background, `lem:real-point` in general). -/
theorem guardedFam_relic {cube : π.Idx} (R : BoundaryRead Q ρ 𝓡 K P n j Ω X Xd Zs U₀ A D α 𝔅 ts E rb Ωb (B.support {cube})
      (geo.boundaryBondsIn Sg (B.support {cube})) r h)
    {𝒜 : Set (PolydiscFamily (PairOn N (B.support {cube}) × (Site (SequenceAverages.N0 (oldSeq S n)) → GLN) ×
      (Fin j → Form1 N (SequenceAverages.N0 (oldSeq S n)))))}
    {B₀ 𝒩 : ℝ} {anchors : Finset (Site (SequenceAverages.N0 (oldSeq S n)))} {θa : ℝ}
    (hB : B.IsRelicTerm G cube 𝔘 Ωb rb geo Sg 𝒜 B₀ 𝒩 anchors θa) (F : ScaleForms N (SequenceAverages.N0 (oldSeq S n))) (p : Par)
    (h𝒜 : ∀ φ, EvalFamily Q ρ 𝓡 j Ω X (B.support {cube}) (B.domain {cube} F p) φ → φ ∈ 𝒜)
    (hreal : RealPoint Q ρ 𝓡 j Ω X (B.support {cube}) P.U (B.domain {cube} F p)) {m : ℕ} {Za : Set (Tor (ellT S.L S.mT))} {θmv : ℝ}
    (hA : IsAnchored R F p (fun _ : Unit => anchors) (fun _ => m) (fun _ => Za) (fun _ => θmv) fun _ => rb.margin * θa) :
    GuardedFam hG S Xd Zs n Q.βd P.U ts E (fun H => boundaryMoveFn (S := oldSeq S n) hG B {cube} F p U₀ A D (bondsSet S Xd)
        (geo.boundaryBondsIn Sg (B.support {cube})) r h H - boundaryMoveFn (S := oldSeq S n) hG B {cube} F p U₀ A D (bondsSet S Xd)
          (geo.boundaryBondsIn Sg (B.support {cube})) r h 0) (B₀ * 𝒩) := by
  refine guardedFam_relicMoveFn (α := α) K R.seq hG R.complexified hB R.support_blocks F p R.current_mem R.rotation_mem R.boundary_small R.E_pos
    (fun H hH t ht h1 h2 => hA.mem_domain hH ht h1 h2) fun H hH t τ hτ0 hτ h1 h2 => h𝒜 _ ⟨P.U, fun s hs => ?_, hreal⟩
  change Fin 1 → ℂ at s
  have h3 : ‖s 0‖ < τ := by
    have h4 : dist (s 0) 0 < τ := hs (0 : Fin 1) (Set.mem_univ _)
    rwa [dist_zero_right] at h4
  have hH' : ∀ ν x, (s 0 • H) ν x ∈ G.lieC := fun ν x => (G.lieCSubmodule hG).smul_mem _ (hH ν x)
  exact ⟨_, R.joined hH' (t := τ * t) hτ (h1.smul h3.le), rfl, rfl, rfl, rfl, R.pairRestrict_move hH'⟩

end BoundaryRead

end Read

end CoreLean.WilsonLoop

end
