module

public import CoreLean.WilsonLoop.Core.BoundaryMove
public import CoreLean.WilsonLoop.Core.BoundaryPotentials
public import CoreLean.WilsonLoop.Core.PairAnalytic
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic

/-!
# A boundary term as a function of the move

`eq:boundary-move` and `prop:boundary-potentials`(i) (Core, `BALABAN_CORE.tex`): for a boundary term `𝐁(X, ·)` the function
`Φ_𝐁(𝐇) = 𝐁(X, (e^{ia₀𝐇}𝐔, J)|_{X^♮}, Ad_{u_𝐇⁻¹r}F, 𝒯_𝐇h)` at the configuration `𝐔 = e^{ia₀A}U₀`.

* `HolomorphicAlongFamilies.analyticAt_comp`: a function which is holomorphic along the families in a set is analytic along
  every map into it which is holomorphic near a point.
* `moveForm`: the part of a form on a set `W` of bonds, projected onto `𝔤ᶜ`; `Φ_𝐁` reads the form through it.
* `boundaryTriple`, `boundaryMoveFn`: the arguments of the term, and `Φ_𝐁`.
* `boundaryMoveFn_analyticAt`: the holomorphy; `guardedFam_boundaryMoveFn`: the hypothesis `term` of `BoundarySetting`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology
open NormedSpace

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge RetainedUnit AverageHolo PairConcrete RetainedAdmissiblePair WalkLocal
  RetainedSmallField

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

/-- **Analyticity from families**: a function which is holomorphic along the families in `D` is analytic at a point `v₀` of a
finite-dimensional space along a map `ψ` which is holomorphic near `v₀` through the embedding and takes its values in `D` there. -/
theorem HolomorphicAlongFamilies.analyticAt_comp {P E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {e : P → E} {D : Set P} {f : P → ℂ}
    (hf : HolomorphicAlongFamilies e Set.univ D f) {ψ : V → P} {v₀ : V}
    (hψ : ∀ᶠ v in 𝓝 v₀, DifferentiableAt ℂ (e ∘ ψ) v) (hD : ∀ᶠ v in 𝓝 v₀, ψ v ∈ D) : AnalyticAt ℂ (f ∘ ψ) v₀ := by
  let L : V ≃L[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFunL
  have hL : Filter.Tendsto L.symm (𝓝 (L v₀)) (𝓝 v₀) := by
    have h1 := L.symm.continuous.tendsto (L v₀)
    rwa [L.symm_apply_apply] at h1
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hL.eventually (hψ.and hD))
  have h2 : AnalyticOnNhd ℂ (f ∘ (ψ ∘ L.symm)) (Metric.ball (L v₀) r) :=
    hf.analyticOnNhd_comp_ball (σ := Equiv.refl _) (Set.mem_univ _)
      (fun w hw => ((hball w hw).1.comp w L.symm.differentiableAt).differentiableWithinAt) fun w hw => (hball w hw).2
  have h3 := h2 (L v₀) (Metric.mem_ball_self hr)
  have h4 : AnalyticAt ℂ ((f ∘ (ψ ∘ L.symm)) ∘ L) v₀ := AnalyticAt.comp h3 (L.analyticAt v₀)
  refine h4.congr (Filter.Eventually.of_forall fun v => ?_)
  show f (ψ (L.symm (L v))) = f (ψ v)
  rw [L.symm_apply_apply]

/-! ### The function -/

variable {G : GaugeGroup N}

open Classical in
/-- The part of a form on a set of bonds. -/
def cutForm {n : ℕ} (W : Set (Fin 4 × Site n)) (H : Form1 N n) : Form1 N n := fun μ x => if (μ, x) ∈ W then H μ x else 0

/-- **The form of a move**: the part of a form on the set `W` of bonds, projected onto `𝔤ᶜ`. -/
def moveForm (hG : G.LieInput) (S : SeqDom) (W : Set (Fin 4 × Fine[S])) : Forms[S] →L[ℂ] Forms[S] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => cutForm W (projF hG S H)
      map_add' := fun H H' => by
        funext μ x
        simp only [cutForm, map_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c H => by
        funext μ x
        simp only [cutForm, map_smul, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }

theorem moveForm_apply (hG : G.LieInput) (S : SeqDom) (W : Set (Fin 4 × Fine[S])) (H : Forms[S]) :
    moveForm hG S W H = cutForm W (projF hG S H) := rfl

theorem moveForm_of_mem {hG : G.LieInput} {S : SeqDom} {W : Set (Fin 4 × Fine[S])} {H : Forms[S]}
    (hH : ∀ ν x, H ν x ∈ G.lieC) : moveForm hG S W H = cutForm W H := by
  rw [moveForm_apply, projF_of_mem hH]

theorem moveForm_mem (hG : G.LieInput) (S : SeqDom) (W : Set (Fin 4 × Fine[S])) (H : Forms[S]) (ν : Fin 4) (x : Fine[S]) :
    moveForm hG S W H ν x ∈ G.lieC := by
  rw [moveForm_apply]
  unfold cutForm
  split_ifs
  · exact (JacZ.projC hG (H ν x)).2
  · exact (GaugeGroup.lieCSubmodule hG).zero_mem

/-- The restriction of a configuration and a form to the bonds of a set. -/
def pairRestrict {n : ℕ} [NeZero n] (X : Finset (Site n)) (q : Config N n × Form1 N n) : PairOn N X :=
  ⟨fun b => q.1 b.1.1 b.1.2, fun b => q.2 b.1.1 b.1.2⟩

section Move

variable {S : SeqDom} {π : CubeGrid (SequenceAverages.N0 S)} {j : ℕ} {P : Type*}

/-- **The arguments of a term along a move** (`eq:boundary-move`, `eq:boundary-move-pairs`): the moved pair over `(𝐔, J(𝐔) + D)`,
`𝐔 = e^{ia₀A}U₀`, that is, `e^{ia₀𝐇}𝐔` with its current plus the form `D`, which is zero at the background,
on the set `Y`; the rotation `u_𝐇⁻¹r`; and the boundary field `𝒯_𝐇h` on the sets `Sb`. -/
def boundaryTriple (hG : G.LieInput) (U₀ : Cfg[S]) (A D : Forms[S]) (W : Set (Fin 4 × Fine[S])) (Y : Finset Fine[S])
    (Sb : ℕ → Set (Fin 4 × Fine[S])) (r : Fine[S] → GLN) (h : Fin j → Forms[S]) (H : Forms[S]) :
    PairOn N Y × (Fine[S] → GLN) × (Fin j → Forms[S]) :=
  (pairRestrict Y (moveC (moveC U₀ (aC S • A)) (aC S • moveForm hG S W H),
    current (aC S) hG (moveC (moveC U₀ (aC S • A)) (aC S • moveForm hG S W H)) + D),
    moveRotation S U₀ A (moveForm hG S W H) Y r, moveField S U₀ A (moveForm hG S W H) Sb h)

/-- **`Φ_𝐁(𝐇)`** (`eq:boundary-move`). -/
def boundaryMoveFn (hG : G.LieInput) (B : BoundaryFamily N π j P) (X : Finset π.Idx) (F : ScaleForms N (SequenceAverages.N0 S))
    (p : P) (U₀ : Cfg[S]) (A D : Forms[S]) (W : Set (Fin 4 × Fine[S])) (Sb : ℕ → Set (Fin 4 × Fine[S])) (r : Fine[S] → GLN)
    (h : Fin j → Forms[S]) (H : Forms[S]) : ℂ :=
  let t := boundaryTriple hG U₀ A D W (B.support X) Sb r h H
  B X t.1 F p t.2.1 t.2.2

variable [NeZero N]

/-- The arguments of the term are holomorphic in the form. -/
theorem analyticAt_boundaryTriple {h₀ : ℕ} {c C : ℝ} (K : MoveConst G h₀ c C) (hS : MoveSeq h₀ S) (hG : G.LieInput) {U₀ : Cfg[S]}
    {A D : Forms[S]} {W : Set (Fin 4 × Fine[S])} {α : ℝ} {H : Forms[S]} {𝔅 : Set (BPt S)} (hs : SmallMove G S c U₀ A (moveForm hG S W H) α 𝔅)
    (Y : Finset Fine[S]) (hY : ∀ x ∈ Y, x ∈ blockSet S 𝔅) {Sb : ℕ → Set (Fin 4 × Fine[S])} {h : Fin j → Forms[S]}
    (hb : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → (∃ p₁ p₂ : BPt S, MoveBlocks S U₀ α 𝔅 i p₁ p₂ μ (crd S i (S.ef x))) ∧
      h i μ x ∈ G.lieC ∧ ‖h i μ x‖ ≤ 1 / 16) (r : Fine[S] → GLN) :
    AnalyticAt ℂ (fun H => (((boundaryTriple hG U₀ A D W Y Sb r h H).1.toAmbient,
      (fun x => ((boundaryTriple hG U₀ A D W Y Sb r h H).2.1 x : Mat)), (boundaryTriple hG U₀ A D W Y Sb r h H).2.2) :
        PairOn.Ambient N Y × (Fine[S] → Mat) × (Fin j → Forms[S]))) H := by
  have hM := (moveForm hG S W).analyticAt H
  have hU : ∀ ν x, AnalyticAt ℂ (fun H => ((moveC (moveC U₀ (aC S • A)) (aC S • moveForm hG S W H) ν x : GLN) : Mat)) H :=
    fun ν x => (RelativeAverage.moveC_analyticAt (moveC U₀ (aC S • A)) (aC S • moveForm hG S W H) ν x).comp_of_eq
      (hM.fun_const_smul (c := aC S)) rfl
  have hJ := analyticAt_current (aC S) hG hU
  refine AnalyticAt.prod (AnalyticAt.prod (AnalyticAt.pi fun b => hU _ _) (AnalyticAt.pi fun b => ?_))
    (AnalyticAt.prod (AnalyticAt.pi fun x => ?_) (AnalyticAt.pi fun i => AnalyticAt.pi fun μ => AnalyticAt.pi fun x => ?_))
  · exact ((analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hJ b.1.1)) b.1.2).add analyticAt_const
  · have h1 : AnalyticAt ℂ (fun H => (moveGauge S U₀ A (moveForm hG S W H) Y x : Mat)) H := by
      by_cases hx : x ∈ Y
      swap
      · simp only [moveGauge, hx, ite_false]; exact analyticAt_const
      simp only [moveGauge, hx, ite_true]
      exact (K.holo S hS U₀ A _ α 𝔅 hs x (hY x hx)).1.comp_of_eq (g := fun z : Forms[S] × Forms[S] => (pairTransformation S U₀ z.1 z.2 x : Mat))
        (f := fun H => (A, moveForm hG S W H)) (analyticAt_const.prod hM) rfl
    exact (inv_analyticAt h1).mul analyticAt_const
  · show AnalyticAt ℂ (fun H => moveField S U₀ A (moveForm hG S W H) Sb h i μ x) H
    unfold moveField
    by_cases hm : (μ, x) ∈ Sb (i + 1)
    · simp only [hm, ite_true]
      obtain ⟨⟨p₁, p₂, hB⟩, h1, h2⟩ := hb i μ x hm
      have h3 := (K.field S hS U₀ A _ α 𝔅 hs i p₁ p₂ μ _ hB c K.c_pos.le le_rfl (fun ρ z hz hz' =>
        (hB.scaled_le hz (hs.size ρ z (hB.subset hz) (hB.subset hz')).2).1) _ h1 h2).2.2
      exact h3.comp_of_eq (g := fun z : Forms[S] × Forms[S] × Mat => fieldTransport S U₀ z.1 z.2.1 i μ (crd S i (S.ef x)) z.2.2)
        (f := fun H => (A, moveForm hG S W H, h i μ x)) (analyticAt_const.prod (hM.prod analyticAt_const)) rfl
    · simp only [hm, ite_false]
      exact analyticAt_const

/-- **The holomorphy of `Φ_𝐁`** at a form at which, and near which, the move is small and the arguments lie in the domain of the
term. -/
theorem boundaryMoveFn_analyticAt {h₀ : ℕ} {c C : ℝ} (K : MoveConst G h₀ c C) (hS : MoveSeq h₀ S) (hG : G.LieInput)
    (hle : G.carrier ≤ G.complexified) {B : BoundaryFamily N π j P} {𝒟 : Set (Finset π.Idx)}
    {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))} {Ω : ℕ → Finset Fine[S]} {ρ : BoundaryRadii}
    {geo : BoundaryGeometry π} {Sb : ℕ → Set (Fin 4 × Fine[S])} {adm : Finset π.Idx → Set (Fine[S] → GLN)}
    (hB : B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo Sb adm) {X : Finset π.Idx} (hX : X ∈ 𝒟) {𝔅 : Set (BPt S)} (hY : ∀ x ∈ B.support X, x ∈ blockSet S 𝔅) (F : ScaleForms N (SequenceAverages.N0 S))
    (p : P) {U₀ : Cfg[S]} {A D : Forms[S]} (hD : ∀ ν x, D ν x ∈ G.lieC) {W : Set (Fin 4 × Fine[S])} {α : ℝ} {r : Fine[S] → GLN}
    (hr : ∀ x, r x ∈ G.complexified) {h : Fin j → Forms[S]}
    (hb : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sb (B.support X) (i + 1) →
      (∃ p₁ p₂ : BPt S, MoveBlocks S U₀ α 𝔅 i p₁ p₂ μ (crd S i (S.ef x))) ∧ h i μ x ∈ G.lieC ∧ ‖h i μ x‖ ≤ 1 / 16) {H : Forms[S]}
    (hs : ∀ᶠ H' in 𝓝 H, SmallMove G S c U₀ A (moveForm hG S W H') α 𝔅 ∧
      boundaryTriple hG U₀ A D W (B.support X) (geo.boundaryBondsIn Sb (B.support X)) r h H' ∈ B.domain X F p) :
    AnalyticAt ℂ (boundaryMoveFn hG B X F p U₀ A D W (geo.boundaryBondsIn Sb (B.support X)) r h) H := by
  refine HolomorphicAlongFamilies.analyticAt_comp (hB.holomorphicAlong X hX F p)
    (ψ := boundaryTriple hG U₀ A D W (B.support X) (geo.boundaryBondsIn Sb (B.support X)) r h) ?_ ?_
  · exact hs.mono fun H' h1 => (analyticAt_boundaryTriple K hS hG h1.1 (B.support X) hY hb r).differentiableAt
  · refine hs.mono fun H' h1 => ⟨h1.2, ?_, ?_, ?_⟩
    · have hsm := h1.1
      have hexp : ∀ (E : Forms[S]), (∀ ν x, E ν x ∈ G.lieC) → ∀ ν x, expU (Complex.I • (aC S • E) ν x) ∈ G.complexified :=
        fun E hE ν x => expU_mem_complexified hG ((GaugeGroup.lieCSubmodule hG).smul_mem _ (hE ν x))
      have hmem : ∀ ν x, moveC (moveC U₀ (aC S • A)) (aC S • moveForm hG S W H') ν x ∈ G.complexified := fun ν x =>
        G.complexified.mul_mem (hexp _ (fun ν x => (hsm.mem ν x).2) ν x) (G.complexified.mul_mem
          (hexp _ (fun ν x => (hsm.mem ν x).1) ν x) (hle (hsm.gauge ν x)))
      exact fun b => ⟨hmem _ _, (G.lieCSubmodule hG).add_mem (current_mem_lieC (aC S) hG hmem _ _) (hD _ _)⟩
    · exact fun x => G.complexified.mul_mem (G.complexified.inv_mem (moveGauge_mem_complexified K hS h1.1 hY x)) (hr x)
    · exact fun i μ x hx => ((hB.domain_admissible X hX F p _ h1.2).2 i μ x hx).1

omit [NeZero N] in
/-- `Φ_𝐁` reads the form at the bonds of `W` only. -/
theorem boundaryMoveFn_reads (hG : G.LieInput) {B : BoundaryFamily N π j P} {X : Finset π.Idx}
    {F : ScaleForms N (SequenceAverages.N0 S)} {p : P} {U₀ : Cfg[S]} {A D : Forms[S]} {W : Set (Fin 4 × Fine[S])}
    {Sb : ℕ → Set (Fin 4 × Fine[S])} {r : Fine[S] → GLN} {h : Fin j → Forms[S]} {H H' : Forms[S]}
    (hH : ∀ b ∈ W, H b.1 b.2 = H' b.1 b.2) :
    boundaryMoveFn hG B X F p U₀ A D W Sb r h H = boundaryMoveFn hG B X F p U₀ A D W Sb r h H' := by
  have e : moveForm hG S W H = moveForm hG S W H' := by
    rw [moveForm_apply, moveForm_apply]
    funext μ x
    unfold cutForm
    split_ifs with hW
    · rw [projF_apply, projF_apply, hH _ hW]
    · rfl
  unfold boundaryMoveFn boundaryTriple
  rw [e]

/-- `Φ_𝐁(0)` is the term at the configuration `𝐔`, at the rotation `r`, and at the boundary field `h`. -/
theorem boundaryMoveFn_zero {h₀ : ℕ} {c C : ℝ} (K : MoveConst G h₀ c C) (hS : MoveSeq h₀ S) (hG : G.LieInput)
    {B : BoundaryFamily N π j P} {X : Finset π.Idx} {F : ScaleForms N (SequenceAverages.N0 S)} {p : P} {U₀ : Cfg[S]}
    {A D : Forms[S]} {α : ℝ} {𝔅 : Set (BPt S)} (hs : SmallMove G S c U₀ A 0 α 𝔅) {W : Set (Fin 4 × Fine[S])} {Sb : ℕ → Set (Fin 4 × Fine[S])}
    {h : Fin j → Forms[S]} (hb : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) →
      (∃ p₁ p₂ : BPt S, MoveBlocks S U₀ α 𝔅 i p₁ p₂ μ (crd S i (S.ef x))) ∧ h i μ x ∈ G.lieC ∧ ‖h i μ x‖ ≤ 1 / 16)
    {r : Fine[S] → GLN} :
    boundaryMoveFn hG B X F p U₀ A D W Sb r h 0 =
      B X (pairRestrict (B.support X) (moveC U₀ (aC S • A), current (aC S) hG (moveC U₀ (aC S • A)) + D)) F p r h := by
  have e1 : moveC (moveC U₀ (aC S • A)) (aC S • (0 : Forms[S])) = moveC U₀ (aC S • A) := by
    funext ν x
    refine Units.ext ?_
    show ((expU (Complex.I • (aC S • (0 : Mat))) * moveC U₀ (aC S • A) ν x : GLN) : Mat) = _
    rw [Units.val_mul, expU_val, smul_zero, smul_zero, exp_zero, one_mul]
  have e2 : moveRotation S U₀ A 0 (B.support X) r = r := by
    funext x
    unfold moveRotation
    rw [moveGauge_zero, Pi.one_apply, _root_.inv_one, one_mul]
  have e3 : moveField S U₀ A 0 Sb h = h := by
    funext i μ x
    unfold moveField
    split_ifs with hm
    · obtain ⟨⟨p₁, p₂, hB⟩, h1, h2⟩ := hb i μ x hm
      have h3 := (K.field S hS U₀ A 0 α 𝔅 hs i p₁ p₂ μ _ hB 0 le_rfl K.c_pos.le (fun ρ z _ _ => by simp) _ h1 h2).1
      rw [mul_zero] at h3
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)
    · rfl
  unfold boundaryMoveFn boundaryTriple
  rw [map_zero, e1, e2, e3]

end Move

/-! ### The guarded family -/

section Guarded

variable [NeZero N] {S : SeqDom} {n : ℕ}

/-- The numbers of a form are bounded by a multiple of its norm. -/
theorem exists_fieldBounds_le (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (n : ℕ) (V : Cfg[S]) (β : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ H : Forms[S], FieldBounds S X n V β (C * ‖H‖) H := by
  classical
  let b := Module.finBasis ℂ Forms[S]
  let e : Forms[S] →L[ℂ] (Fin (Module.finrank ℂ Forms[S]) → ℂ) := (b.equivFunL : Forms[S] →L[ℂ] _)
  choose D hD using fun i => (⟨_, FieldBounds.self S X n V β (b i)⟩ : ∃ D, FieldBounds S X n V β D (b i))
  have hD0 : ∀ i, 0 ≤ D i := fun i => (hD i).nonneg
  refine ⟨∑ i, ‖e‖ * D i, Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hD0 i), fun H => ?_⟩
  have key : ∀ s : Finset (Fin (Module.finrank ℂ Forms[S])), FieldBounds S X n V β (∑ i ∈ s, (‖e‖ * ‖H‖) * D i)
      (∑ i ∈ s, e H i • b i) := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact FieldBounds.zero_form S X n V β
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact ((hD i).smul ((norm_le_pi_norm (e H) i).trans (e.le_opNorm H))).add ih
  have h1 := key Finset.univ
  have e1 : ∑ i, e H i • b i = H := b.sum_equivFun H
  rw [e1] at h1
  refine h1.mono_h (le_of_eq ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The holomorphy of `Φ_𝐁` at a form with numbers less than `t_*`, on the inner set less than `t_*E`, if at all these forms the move
is small and the arguments lie in the domain of the term. -/
theorem boundaryMoveFn_analyticAt_of_fieldBounds {h₀ : ℕ} {c C : ℝ} (K : MoveConst G h₀ c C) (hS : MoveSeq h₀ (oldSeq S n)) (hG : G.LieInput)
    (hle : G.carrier ≤ G.complexified)
    {π : CubeGrid (SequenceAverages.N0 (oldSeq S n))} {j : ℕ} {P : Type*} {B : BoundaryFamily N π j P}
    {𝒟 : Set (Finset π.Idx)} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))} {Ω : ℕ → Finset Fine[oldSeq S n]}
    {ρ : BoundaryRadii} {geo : BoundaryGeometry π} {Sb : ℕ → Set (Fin 4 × Fine[oldSeq S n])}
    {adm : Finset π.Idx → Set (Fine[oldSeq S n] → GLN)} (hB : B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo Sb adm) {X : Finset π.Idx}
    (hX : X ∈ 𝒟) {𝔅 : Set (BPt (oldSeq S n))} (hY : ∀ x ∈ B.support X, x ∈ blockSet (oldSeq S n) 𝔅) (F : ScaleForms N (SequenceAverages.N0 (oldSeq S n))) (p : P) {U₀ : Cfg[oldSeq S n]} {A D : Forms[oldSeq S n]}
    (hD : ∀ ν x, D ν x ∈ G.lieC) {W : Set (Fin 4 × Fine[oldSeq S n])} {α : ℝ} {r : Fine[oldSeq S n] → GLN} (hr : ∀ x, r x ∈ G.complexified)
    {h : Fin j → Forms[oldSeq S n]}
    (hb : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sb (B.support X) (i + 1) →
      (∃ p₁ p₂ : BPt (oldSeq S n), MoveBlocks (oldSeq S n) U₀ α 𝔅 i p₁ p₂ μ (crd (oldSeq S n) i ((oldSeq S n).ef x))) ∧
        h i μ x ∈ G.lieC ∧ ‖h i μ x‖ ≤ 1 / 16)
    {Z Zs : Set (Tor (ellT S.L S.mT))} {V : Cfg[S]} {β ts E : ℝ} (hE : 0 < E)
    (hdom : ∀ H : Forms[S], (∀ ν x, H ν x ∈ G.lieC) → ∀ t < ts, FieldBounds S Z n V β t H → FieldBounds S Zs n V β (t * E) H →
      SmallMove G (oldSeq S n) c U₀ A (cutForm W H) α 𝔅 ∧
        boundaryTriple (S := oldSeq S n) hG U₀ A D W (B.support X) (geo.boundaryBondsIn Sb (B.support X)) r h H ∈ B.domain X F p)
    {H : Forms[S]} (hH : ∀ ν x, H ν x ∈ G.lieC) {t : ℝ} (ht : t < ts) (h1 : FieldBounds S Z n V β t H)
    (h2 : FieldBounds S Zs n V β (t * E) H) :
    AnalyticAt ℂ (boundaryMoveFn (S := oldSeq S n) hG B X F p U₀ A D W (geo.boundaryBondsIn Sb (B.support X)) r h) H := by
  refine boundaryMoveFn_analyticAt (α := α) K hS hG hle hB hX hY F p hD hr hb ?_
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_fieldBounds_le (N := N) S Z n V β
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_fieldBounds_le (N := N) S Zs n V β
  have hcont : Filter.Tendsto (fun H' : Forms[S] => ‖projF hG S (H' - H)‖) (𝓝 H) (𝓝 0) := by
    have h3 : Continuous fun H' : Forms[S] => ‖projF hG S (H' - H)‖ :=
      ((projF hG S).continuous.comp (continuous_id.sub continuous_const)).norm
    have h4 := h3.tendsto H
    simpa only [sub_self, map_zero, norm_zero] using h4
  have hδ : 0 < min ((ts - t) / 2 / (C₁ + 1)) ((ts - t) / 2 * E / (C₂ + 1)) := by
    have := sub_pos.2 ht
    exact lt_min (by positivity) (by positivity)
  refine (hcont.eventually (gt_mem_nhds hδ)).mono fun H' h3 => ?_
  set D' := projF hG S (H' - H) with hD'
  have e : projF hG S H' = H + D' := by
    rw [hD', map_sub, projF_of_mem hH]; abel
  have hmem : ∀ ν x, (H + D') ν x ∈ G.lieC := fun ν x => by rw [← e]; exact (JacZ.projC hG (H' ν x)).2
  have k1 : C₁ * ‖D'‖ ≤ (ts - t) / 2 := by
    have h4 := (lt_div_iff₀ (by positivity : 0 < C₁ + 1)).1 (h3.trans_le (min_le_left _ _))
    linarith only [h4, norm_nonneg D']
  have k2 : C₂ * ‖D'‖ ≤ (ts - t) / 2 * E := by
    have h4 := (lt_div_iff₀ (by positivity : 0 < C₂ + 1)).1 (h3.trans_le (min_le_right _ _))
    linarith only [h4, norm_nonneg D']
  have h5 := hdom (H + D') hmem ((t + ts) / 2) (by linarith only [ht]) ((h1.add (hb₁ D')).mono_h (by linarith only [k1]))
    ((h2.add (hb₂ D')).mono_h (by linarith only [k2]))
  have e1 : moveForm hG (oldSeq S n) W H' = cutForm W (H + D') := by rw [← e]; rfl
  have e2 : moveForm hG (oldSeq S n) W (H + D') = cutForm W (H + D') := moveForm_of_mem hmem
  refine ⟨by rw [e1]; exact h5.1, ?_⟩
  have h6 := h5.2
  unfold boundaryTriple at h6 ⊢
  rw [e2] at h6
  rw [e1]
  exact h6

/-- **The function of a boundary term is a guarded family** (`prop:boundary-potentials`(i)): if at the forms with numbers less than
`t_*`, on the inner set less than `t_*E`, the move is small and the arguments lie in the domain of the term, then `Φ_𝐁` is
holomorphic and at most `B₀e^{-κd_j(X)}` there. The transformation and the transport are those of the old sequence. -/
theorem guardedFam_boundaryMoveFn {h₀ : ℕ} {c C : ℝ} (K : MoveConst G h₀ c C) (hS : MoveSeq h₀ (oldSeq S n)) (hG : G.LieInput)
    (hle : G.carrier ≤ G.complexified)
    {π : CubeGrid (SequenceAverages.N0 (oldSeq S n))} {j : ℕ} {P : Type*} {B : BoundaryFamily N π j P}
    {𝒟 : Set (Finset π.Idx)} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))} {Ω : ℕ → Finset Fine[oldSeq S n]}
    {ρ : BoundaryRadii} {geo : BoundaryGeometry π} {Sb : ℕ → Set (Fin 4 × Fine[oldSeq S n])}
    {adm : Finset π.Idx → Set (Fine[oldSeq S n] → GLN)} {B₀ κ : ℝ} (hB : B.IsBounded G 𝒟 𝔘 Ω ρ geo Sb adm B₀ κ) {X : Finset π.Idx}
    (hX : X ∈ 𝒟) {𝔅 : Set (BPt (oldSeq S n))} (hY : ∀ x ∈ B.support X, x ∈ blockSet (oldSeq S n) 𝔅) (F : ScaleForms N (SequenceAverages.N0 (oldSeq S n))) (p : P) {U₀ : Cfg[oldSeq S n]} {A D : Forms[oldSeq S n]}
    (hD : ∀ ν x, D ν x ∈ G.lieC) {W : Set (Fin 4 × Fine[oldSeq S n])} {α : ℝ} {r : Fine[oldSeq S n] → GLN} (hr : ∀ x, r x ∈ G.complexified)
    {h : Fin j → Forms[oldSeq S n]}
    (hb : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sb (B.support X) (i + 1) →
      (∃ p₁ p₂ : BPt (oldSeq S n), MoveBlocks (oldSeq S n) U₀ α 𝔅 i p₁ p₂ μ (crd (oldSeq S n) i ((oldSeq S n).ef x))) ∧
        h i μ x ∈ G.lieC ∧ ‖h i μ x‖ ≤ 1 / 16)
    {Z Zs : Set (Tor (ellT S.L S.mT))} {V : Cfg[S]} {β ts E : ℝ} (hE : 0 < E)
    (hdom : ∀ H : Forms[S], (∀ ν x, H ν x ∈ G.lieC) → ∀ t < ts, FieldBounds S Z n V β t H → FieldBounds S Zs n V β (t * E) H →
      SmallMove G (oldSeq S n) c U₀ A (cutForm W H) α 𝔅 ∧
        boundaryTriple (S := oldSeq S n) hG U₀ A D W (B.support X) (geo.boundaryBondsIn Sb (B.support X)) r h H ∈ B.domain X F p) :
    GuardedFam hG S Z Zs n β V ts E
      (boundaryMoveFn (S := oldSeq S n) hG B X F p U₀ A D W (geo.boundaryBondsIn Sb (B.support X)) r h) (B₀ * Real.exp (-κ * π.linSize X)) where
  holo _ hH _ ht h1 h2 := boundaryMoveFn_analyticAt_of_fieldBounds K hS hG hle hB.toIsBoundaryShape hX hY F p hD hr hb hE hdom hH ht h1 h2
  bound H hH t ht h1 h2 := hB.norm_le X hX F p _ (hdom H hH t ht h1 h2).2

/-- The family of the arguments of a term along the line `λ ↦ λ𝐇`, `|λ| < R`. -/
def moveLine {S : SeqDom} {j : ℕ} (hG : G.LieInput) (U₀ : Cfg[S]) (A D : Forms[S]) (W : Set (Fin 4 × Fine[S])) (Y : Finset Fine[S])
    (Sb : ℕ → Set (Fin 4 × Fine[S])) (r : Fine[S] → GLN) (h : Fin j → Forms[S]) (H : Forms[S]) (R : ℝ) :
    PolydiscFamily (PairOn N Y × (Fine[S] → GLN) × (Fin j → Forms[S])) :=
  ⟨1, 0, fun _ => R, fun s => boundaryTriple hG U₀ A D W Y Sb r h (s 0 • H)⟩

/-- **The function of a relic term**: the same for `Φ_𝐁 - Φ_𝐁(0)`, with the bound `b` of the difference of two values, if the families
along the lines are of the class `𝒜` along which the term varies by at most `b`. -/
theorem guardedFam_moveFn_sub {h₀ : ℕ} {c C : ℝ} (K : MoveConst G h₀ c C) (hS : MoveSeq h₀ (oldSeq S n)) (hG : G.LieInput)
    (hle : G.carrier ≤ G.complexified)
    {π : CubeGrid (SequenceAverages.N0 (oldSeq S n))} {j : ℕ} {P : Type*} {B : BoundaryFamily N π j P}
    {𝒟 : Set (Finset π.Idx)} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))} {Ω : ℕ → Finset Fine[oldSeq S n]}
    {ρ : BoundaryRadii} {geo : BoundaryGeometry π} {Sb : ℕ → Set (Fin 4 × Fine[oldSeq S n])}
    {adm : Finset π.Idx → Set (Fine[oldSeq S n] → GLN)} (hB : B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo Sb adm) {X : Finset π.Idx} (hX : X ∈ 𝒟)
    {𝒜 : Set (PolydiscFamily (PairOn N (B.support X) × (Fine[oldSeq S n] → GLN) × (Fin j → Forms[oldSeq S n])))}
    {b : ℝ} (hV : B.VariesBy X 𝒜 b)
    {𝔅 : Set (BPt (oldSeq S n))} (hY : ∀ x ∈ B.support X, x ∈ blockSet (oldSeq S n) 𝔅)
    (F : ScaleForms N (SequenceAverages.N0 (oldSeq S n))) (p : P) {U₀ : Cfg[oldSeq S n]} {A D : Forms[oldSeq S n]}
    (hD : ∀ ν x, D ν x ∈ G.lieC) {W : Set (Fin 4 × Fine[oldSeq S n])} {α : ℝ} {r : Fine[oldSeq S n] → GLN} (hr : ∀ x, r x ∈ G.complexified)
    {h : Fin j → Forms[oldSeq S n]}
    (hb : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sb (B.support X) (i + 1) →
      (∃ p₁ p₂ : BPt (oldSeq S n), MoveBlocks (oldSeq S n) U₀ α 𝔅 i p₁ p₂ μ (crd (oldSeq S n) i ((oldSeq S n).ef x))) ∧
        h i μ x ∈ G.lieC ∧ ‖h i μ x‖ ≤ 1 / 16)
    {Z Zs : Set (Tor (ellT S.L S.mT))} {V : Cfg[S]} {β ts E : ℝ} (hE : 0 < E)
    (hdom : ∀ H : Forms[S], (∀ ν x, H ν x ∈ G.lieC) → ∀ t < ts, FieldBounds S Z n V β t H → FieldBounds S Zs n V β (t * E) H →
      SmallMove G (oldSeq S n) c U₀ A (cutForm W H) α 𝔅 ∧
        boundaryTriple (S := oldSeq S n) hG U₀ A D W (B.support X) (geo.boundaryBondsIn Sb (B.support X)) r h H ∈ B.domain X F p)
    (hline : ∀ H : Forms[S], (∀ ν x, H ν x ∈ G.lieC) → ∀ t R : ℝ, 0 < R → R * t ≤ ts → FieldBounds S Z n V β t H →
      FieldBounds S Zs n V β (t * E) H →
        moveLine (S := oldSeq S n) hG U₀ A D W (B.support X) (geo.boundaryBondsIn Sb (B.support X)) r h H R ∈ 𝒜) :
    GuardedFam hG S Z Zs n β V ts E
      (fun H => boundaryMoveFn (S := oldSeq S n) hG B X F p U₀ A D W (geo.boundaryBondsIn Sb (B.support X)) r h H -
        boundaryMoveFn (S := oldSeq S n) hG B X F p U₀ A D W (geo.boundaryBondsIn Sb (B.support X)) r h 0) b where
  holo _ hH _ ht h1 h2 := (boundaryMoveFn_analyticAt_of_fieldBounds K hS hG hle hB hX hY F p hD hr hb hE hdom hH ht
    h1 h2).sub analyticAt_const
  bound H hH t ht h1 h2 := by
    have ht0 := h1.nonneg
    have ht' : 0 < (t + ts) / 2 := by linarith only [ht, ht0]
    have hR : 1 < ts / ((t + ts) / 2) := (one_lt_div ht').2 (by linarith only [ht])
    have e : ts / ((t + ts) / 2) * ((t + ts) / 2) = ts := div_mul_cancel₀ _ ht'.ne'
    have hmem := hline H hH ((t + ts) / 2) (ts / ((t + ts) / 2)) (zero_lt_one.trans hR) e.le (h1.mono_h (by linarith only [ht]))
      (h2.mono_h (mul_le_mul_of_nonneg_right (by linarith only [ht]) hE.le))
    set φ := moveLine (S := oldSeq S n) hG U₀ A D W (B.support X) (geo.boundaryBondsIn Sb (B.support X)) r h H
      (ts / ((t + ts) / 2)) with hφ
    have hs : ∀ s : Fin 1 → ℂ, s ∈ φ.domain → SmallMove G (oldSeq S n) c U₀ A (cutForm W (s 0 • H)) α 𝔅 ∧ φ.toFun s ∈ B.domain X F p := by
      intro s hs
      have h3 : ‖s 0‖ < ts / ((t + ts) / 2) := by
        have h4 : dist (s 0) 0 < ts / ((t + ts) / 2) := hs (0 : Fin 1) (Set.mem_univ _)
        rwa [dist_zero_right] at h4
      have h5 : ‖s 0‖ * ((t + ts) / 2) < ts := (mul_lt_mul_of_pos_right h3 ht').trans_eq e
      refine hdom (s 0 • H) (fun ν x => (GaugeGroup.lieCSubmodule hG).smul_mem _ (hH ν x)) _ h5 ?_ ?_
      · exact (h1.mono_h (by linarith only [ht])).smul le_rfl
      · rw [mul_assoc]
        exact (h2.mono_h (mul_le_mul_of_nonneg_right (by linarith only [ht]) hE.le)).smul le_rfl
    have hhol : φ.IsHolomorphic (B.tripleEmbedding X) := fun (s : Fin 1 → ℂ) hs' => by
      have e2 : moveForm hG (oldSeq S n) W (s 0 • H) = cutForm W (s 0 • H) :=
        moveForm_of_mem fun ν x => (GaugeGroup.lieCSubmodule hG).smul_mem _ (hH ν x)
      have h3 := analyticAt_boundaryTriple (S := oldSeq S n) (D := D) (W := W) (H := s 0 • H) K hS hG (by rw [e2]; exact (hs s hs').1)
        (B.support X) hY hb r
      have h4 : AnalyticAt ℂ (fun s : Fin 1 → ℂ => s 0 • H) s :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt s).smul analyticAt_const
      exact (AnalyticAt.comp_of_eq h3 h4 rfl).differentiableAt.differentiableWithinAt
    have m1 : (fun _ => 1 : Fin 1 → ℂ) ∈ φ.domain := fun i _ => by
      show dist (1 : ℂ) 0 < ts / ((t + ts) / 2)
      rwa [dist_zero_right, norm_one]
    have m0 : (fun _ => 0 : Fin 1 → ℂ) ∈ φ.domain := fun i _ => by
      show dist (0 : ℂ) 0 < ts / ((t + ts) / 2)
      rw [dist_self]
      exact one_pos.trans hR
    have h6 := hV F p φ hmem hhol (fun s hs' => (hs s hs').2) _ m1 _ m0
    have k1 : ((1 : ℂ) • H : Forms[S]) = H := one_smul _ _
    have k0 : ((0 : ℂ) • H : Forms[S]) = 0 := zero_smul _ _
    have h7 : ‖boundaryMoveFn (S := oldSeq S n) hG B X F p U₀ A D W (geo.boundaryBondsIn Sb (B.support X)) r h
        ((1 : ℂ) • H) - boundaryMoveFn (S := oldSeq S n) hG B X F p U₀ A D W
          (geo.boundaryBondsIn Sb (B.support X)) r h ((0 : ℂ) • H)‖ ≤ b := h6
    rw [k1, k0] at h7
    exact h7

/-- **The function of a relic term**: the same for `Φ_𝐁 - Φ_𝐁(0)`, with the bound `B₀𝒩` of the difference of two values, if the families
along the lines are of the class of the term. -/
theorem guardedFam_relicMoveFn {h₀ : ℕ} {c C : ℝ} (K : MoveConst G h₀ c C) (hS : MoveSeq h₀ (oldSeq S n)) (hG : G.LieInput)
    (hle : G.carrier ≤ G.complexified)
    {π : CubeGrid (SequenceAverages.N0 (oldSeq S n))} {j : ℕ} {P : Type*} {B : BoundaryFamily N π j P}
    {cube : π.Idx} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))} {Ω : ℕ → Finset Fine[oldSeq S n]}
    {ρ : BoundaryRadii} {geo : BoundaryGeometry π} {Sb : ℕ → Set (Fin 4 × Fine[oldSeq S n])}
    {𝒜 : Set (PolydiscFamily (PairOn N (B.support {cube}) × (Fine[oldSeq S n] → GLN) × (Fin j → Forms[oldSeq S n])))}
    {B₀ 𝒩 : ℝ} {anchors : Finset Fine[oldSeq S n]} {θa : ℝ} (hB : B.IsRelicTerm G cube 𝔘 Ω ρ geo Sb 𝒜 B₀ 𝒩 anchors θa)
    {𝔅 : Set (BPt (oldSeq S n))} (hY : ∀ x ∈ B.support {cube}, x ∈ blockSet (oldSeq S n) 𝔅)
    (F : ScaleForms N (SequenceAverages.N0 (oldSeq S n))) (p : P) {U₀ : Cfg[oldSeq S n]} {A D : Forms[oldSeq S n]}
    (hD : ∀ ν x, D ν x ∈ G.lieC) {W : Set (Fin 4 × Fine[oldSeq S n])} {α : ℝ} {r : Fine[oldSeq S n] → GLN} (hr : ∀ x, r x ∈ G.complexified)
    {h : Fin j → Forms[oldSeq S n]}
    (hb : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sb (B.support {cube}) (i + 1) →
      (∃ p₁ p₂ : BPt (oldSeq S n), MoveBlocks (oldSeq S n) U₀ α 𝔅 i p₁ p₂ μ (crd (oldSeq S n) i ((oldSeq S n).ef x))) ∧
        h i μ x ∈ G.lieC ∧ ‖h i μ x‖ ≤ 1 / 16)
    {Z Zs : Set (Tor (ellT S.L S.mT))} {V : Cfg[S]} {β ts E : ℝ} (hE : 0 < E)
    (hdom : ∀ H : Forms[S], (∀ ν x, H ν x ∈ G.lieC) → ∀ t < ts, FieldBounds S Z n V β t H → FieldBounds S Zs n V β (t * E) H →
      SmallMove G (oldSeq S n) c U₀ A (cutForm W H) α 𝔅 ∧
        boundaryTriple (S := oldSeq S n) hG U₀ A D W (B.support {cube}) (geo.boundaryBondsIn Sb (B.support {cube})) r h H ∈ B.domain {cube} F p)
    (hline : ∀ H : Forms[S], (∀ ν x, H ν x ∈ G.lieC) → ∀ t R : ℝ, 0 < R → R * t ≤ ts → FieldBounds S Z n V β t H →
      FieldBounds S Zs n V β (t * E) H →
        moveLine (S := oldSeq S n) hG U₀ A D W (B.support {cube}) (geo.boundaryBondsIn Sb (B.support {cube})) r h H R ∈ 𝒜) :
    GuardedFam hG S Z Zs n β V ts E
      (fun H => boundaryMoveFn (S := oldSeq S n) hG B {cube} F p U₀ A D W (geo.boundaryBondsIn Sb (B.support {cube})) r h H -
        boundaryMoveFn (S := oldSeq S n) hG B {cube} F p U₀ A D W (geo.boundaryBondsIn Sb (B.support {cube})) r h 0) (B₀ * 𝒩) :=
  guardedFam_moveFn_sub K hS hG hle hB.toIsBoundaryShape rfl hB.dist_le hY F p hD hr hb hE hdom hline

end Guarded

end CoreLean.WilsonLoop

end
