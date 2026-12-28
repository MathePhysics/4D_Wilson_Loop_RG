module

public import CoreLean.WilsonLoop.Core.BoundaryMoveGauge

@[expose] public section

/-!
# The functions of the boundary terms, holomorphic in the data and the form

Core, `prop:boundary-potentials-pairs`(i): the functions `Φ_𝐁` of the moves are holomorphic jointly in the form `𝐇` and in the data over a fixed gauge field `U₀`: the form
`A`, the difference `D` of the second entries, the rotation, and the boundary field.

* `analyticAt_boundaryTriple_family`: the arguments of the term.
* `MoveBase.fn_analyticAt`: the function.
-/

open scoped Classical Matrix Matrix.Norms.L2Operator Topology
open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge RetainedUnit AverageHolo PairConcrete RetainedAdmissiblePair WalkLocal
  RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {j : ℕ} {h₀ : ℕ} {c C α : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U₀ : Config N (SequenceAverages.N0 S)} {A D : E → Form1 N (SequenceAverages.N0 S)} {r : E → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {h : E → Fin j → Form1 N (SequenceAverages.N0 S)}

omit [NeZero N] in
/-- The arguments of the term are holomorphic in the data over a fixed gauge field and in the form. -/
theorem analyticAt_boundaryTriple_family (K : MoveConst G h₀ c C) (hS : MoveSeq h₀ S) (hG : G.LieInput) {W : Set (Fin 4 × Site (SequenceAverages.N0 S))}
    {𝔅 : Set (BPt S)} {q₀ : E × Form1 N (SequenceAverages.N0 S)} (hA : AnalyticAt ℂ A q₀.1) (hD : AnalyticAt ℂ D q₀.1)
    (hr : ∀ x, AnalyticAt ℂ (fun z => (r z x : Matrix (Fin N) (Fin N) ℂ)) q₀.1) (hh : ∀ i, AnalyticAt ℂ (fun z => h z i) q₀.1)
    (hs : SmallMove G S c U₀ (A q₀.1) (moveForm hG S W q₀.2) α 𝔅) (Y : Finset (Site (SequenceAverages.N0 S))) (hY : ∀ x ∈ Y, x ∈ blockSet S 𝔅)
    {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))}
    (hb : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → (∃ p₁ p₂ : BPt S, MoveBlocks S U₀ α 𝔅 i p₁ p₂ μ (crd S i (S.ef x))) ∧
      h q₀.1 i μ x ∈ G.lieC ∧ ‖h q₀.1 i μ x‖ ≤ 1 / 16) :
    AnalyticAt ℂ (fun q : E × Form1 N (SequenceAverages.N0 S) => (((boundaryTriple hG U₀ (A q.1) (D q.1) W Y Sb (r q.1) (h q.1) q.2).1.toAmbient,
      (fun x => ((boundaryTriple hG U₀ (A q.1) (D q.1) W Y Sb (r q.1) (h q.1) q.2).2.1 x : Matrix (Fin N) (Fin N) ℂ)),
      (boundaryTriple hG U₀ (A q.1) (D q.1) W Y Sb (r q.1) (h q.1) q.2).2.2) :
        PairOn.Ambient N Y × (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) × (Fin j → Form1 N (SequenceAverages.N0 S)))) q₀ := by
  have aA : AnalyticAt ℂ (fun q : E × Form1 N (SequenceAverages.N0 S) => A q.1) q₀ := hA.comp_of_eq analyticAt_fst rfl
  have aD : AnalyticAt ℂ (fun q : E × Form1 N (SequenceAverages.N0 S) => D q.1) q₀ := hD.comp_of_eq analyticAt_fst rfl
  have hM : AnalyticAt ℂ (fun q : E × Form1 N (SequenceAverages.N0 S) => moveForm hG S W q.2) q₀ :=
    ((moveForm hG S W).analyticAt q₀.2).comp_of_eq analyticAt_snd rfl
  have hU : ∀ ν x, AnalyticAt ℂ (fun q : E × Form1 N (SequenceAverages.N0 S) =>
      ((moveC (moveC U₀ (aC S • A q.1)) (aC S • moveForm hG S W q.2) ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) q₀ := fun ν x => by
    have h1 : AnalyticAt ℂ (fun q : E × Form1 N (SequenceAverages.N0 S) =>
        ((moveC (fun _ _ => (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (aC S • moveForm hG S W q.2) ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) q₀ :=
      (RelativeAverage.moveC_analyticAt (fun _ _ => (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (aC S • moveForm hG S W q₀.2) ν x).comp_of_eq
        (hM.fun_const_smul (c := aC S)) rfl
    have h2 : AnalyticAt ℂ (fun q : E × Form1 N (SequenceAverages.N0 S) =>
        ((moveC U₀ (aC S • A q.1) ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) q₀ :=
      (RelativeAverage.moveC_analyticAt U₀ (aC S • A q₀.1) ν x).comp_of_eq (aA.fun_const_smul (c := aC S)) rfl
    refine (h1.mul h2).congr (Filter.Eventually.of_forall fun q => ?_)
    simp only [Pi.mul_apply, moveC, Units.val_mul, mul_one]
  have hJ := analyticAt_current (aC S) hG hU
  refine AnalyticAt.prod (AnalyticAt.prod (AnalyticAt.pi fun b => hU _ _) (AnalyticAt.pi fun b => ?_))
    (AnalyticAt.prod (AnalyticAt.pi fun x => ?_) (AnalyticAt.pi fun i => AnalyticAt.pi fun μ => AnalyticAt.pi fun x => ?_))
  · exact ((analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hJ b.1.1)) b.1.2).add ((analyticAt_pi_iff.1 (analyticAt_pi_iff.1 aD b.1.1)) b.1.2)
  · have h1 : AnalyticAt ℂ (fun q : E × Form1 N (SequenceAverages.N0 S) =>
        (moveGauge S U₀ (A q.1) (moveForm hG S W q.2) Y x : Matrix (Fin N) (Fin N) ℂ)) q₀ := by
      by_cases hx : x ∈ Y
      swap
      · simp only [moveGauge, hx, ite_false]; exact analyticAt_const
      simp only [moveGauge, hx, ite_true]
      exact (K.holo S hS U₀ (A q₀.1) _ α 𝔅 hs x (hY x hx)).1.comp_of_eq
        (g := fun z : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) => (pairTransformation S U₀ z.1 z.2 x : Matrix (Fin N) (Fin N) ℂ))
        (f := fun q : E × Form1 N (SequenceAverages.N0 S) => (A q.1, moveForm hG S W q.2)) (aA.prod hM) rfl
    exact (inv_analyticAt h1).mul ((hr x).comp_of_eq analyticAt_fst rfl)
  · have ah : AnalyticAt ℂ (fun q : E × Form1 N (SequenceAverages.N0 S) => h q.1 i μ x) q₀ :=
      analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((hh i).comp_of_eq (f := fun q : E × Form1 N (SequenceAverages.N0 S) => q.1) analyticAt_fst rfl) μ) x
    show AnalyticAt ℂ (fun q : E × Form1 N (SequenceAverages.N0 S) => moveField S U₀ (A q.1) (moveForm hG S W q.2) Sb (h q.1) i μ x) q₀
    unfold moveField
    by_cases hm : (μ, x) ∈ Sb (i + 1)
    · simp only [hm, ite_true]
      obtain ⟨⟨p₁, p₂, hB⟩, h1, h2⟩ := hb i μ x hm
      have h3 := (K.field S hS U₀ (A q₀.1) _ α 𝔅 hs i p₁ p₂ μ _ hB c K.c_pos.le le_rfl (fun ρ z hz hz' =>
        (hB.scaled_le hz (hs.size ρ z (hB.subset hz) (hB.subset hz')).2).1) _ h1 h2).2.2
      exact h3.comp_of_eq (g := fun z : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) × Matrix (Fin N) (Fin N) ℂ =>
          fieldTransport S U₀ z.1 z.2.1 i μ (crd S i (S.ef x)) z.2.2)
        (f := fun q : E × Form1 N (SequenceAverages.N0 S) => (A q.1, moveForm hG S W q.2, h q.1 i μ x)) (aA.prod (hM.prod ah)) rfl
    · simp only [hm, ite_false]
      exact ah

section Function

variable [FiniteDimensional ℂ E] {P : Type*} {n : ℕ} {π : CubeGrid (SequenceAverages.N0 (oldSeq S n))} {B : BoundaryFamily N π j P} {𝒟 : Set (Finset π.Idx)}
  {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))}
  {Ω : ℕ → Finset (Site (SequenceAverages.N0 (oldSeq S n)))} {ρ : BoundaryRadii} {geo : BoundaryGeometry π}
  {Sd : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 (oldSeq S n)))}
  {adm : Finset π.Idx → Set (Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)} {X : Finset π.Idx}
  {W : Set (Fin 4 × Site (SequenceAverages.N0 (oldSeq S n)))}

/-- **The functions `Φ_𝐁` are holomorphic in the data and the form**: over a fixed gauge field `U₀`, if the forms `A`, `D`, the rotation, and the boundary field are holomorphic
functions of a parameter in an open set, at each point of which the function `Φ_𝐁` is defined at the forms of the step. -/
theorem MoveBase.fn_analyticAt (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n)) (hG : G.LieInput) (hle : G.carrier ≤ G.complexified)
    (hB : B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo Sd adm) (hX : X ∈ 𝒟) {F : ScaleForms N (SequenceAverages.N0 (oldSeq S n))} {p : P} {𝔅 : Set (BPt (oldSeq S n))}
    {Ao : Finset (Site (SequenceAverages.N0 (oldSeq S n)))} {ad : Set (Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
    {Z Zs : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)} {β ts ε : ℝ} (hε : 0 < ε) {O : Set E} (hO : IsOpen O)
    (hA : ∀ z ∈ O, AnalyticAt ℂ A z) (hD : ∀ z ∈ O, AnalyticAt ℂ D z) (hr : ∀ z ∈ O, ∀ x, AnalyticAt ℂ (fun z => (r z x : Matrix (Fin N) (Fin N) ℂ)) z)
    (hh : ∀ z ∈ O, ∀ i, AnalyticAt ℂ (fun z => h z i) z)
    (he : ∀ z ∈ O, (⟨U₀, A z, D z, r z, h z⟩ : MoveBase N (SequenceAverages.N0 (oldSeq S n)) j).IsRead hG c α 𝔅 B geo Sd X F p W Ao ad Z Zs V β ts ε)
    {z₀ : E} (hz₀ : z₀ ∈ O) {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ ν x, H ν x ∈ G.lieC) {t : ℝ} (ht : t < ts) (h1 : FieldBounds S Z n V β t H)
    (h2 : FieldBounds S Zs n V β (t * ε) H) :
    AnalyticAt ℂ (fun q : E × Form1 N (SequenceAverages.N0 S) =>
      (⟨U₀, A q.1, D q.1, r q.1, h q.1⟩ : MoveBase N (SequenceAverages.N0 (oldSeq S n)) j).fn hG B geo Sd X F p W q.2) (z₀, H) := by
  -- the forms near `H` are forms of the step
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_fieldBounds_le (N := N) S Z n V β
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_fieldBounds_le (N := N) S Zs n V β
  have hcont : Filter.Tendsto (fun H' : Form1 N (SequenceAverages.N0 S) => ‖projF hG S (H' - H)‖) (𝓝 H) (𝓝 0) := by
    have h3 : Continuous fun H' : Form1 N (SequenceAverages.N0 S) => ‖projF hG S (H' - H)‖ :=
      ((projF hG S).continuous.comp (continuous_id.sub continuous_const)).norm
    have h4 := h3.tendsto H
    simpa only [sub_self, map_zero, norm_zero] using h4
  have hδ : 0 < min ((ts - t) / 2 / (C₁ + 1)) ((ts - t) / 2 * ε / (C₂ + 1)) := by
    have := sub_pos.2 ht
    exact lt_min (by positivity) (by positivity)
  have hs : ∀ᶠ q : E × Form1 N (SequenceAverages.N0 S) in 𝓝 (z₀, H), q.1 ∈ O ∧
      SmallMove G (oldSeq S n) c U₀ (A q.1) (moveForm hG (oldSeq S n) W q.2) α 𝔅 ∧
        boundaryTriple (S := oldSeq S n) hG U₀ (A q.1) (D q.1) W (B.support X) (geo.boundaryBondsIn Sd (B.support X)) (r q.1) (h q.1) q.2 ∈ B.domain X F p := by
    refine Filter.Eventually.mp ((continuous_fst.tendsto (z₀, H)).eventually (hO.mem_nhds hz₀)) (Filter.Eventually.mp
      ((hcont.comp (continuous_snd.tendsto (z₀, H))).eventually_lt_const hδ) (Filter.Eventually.of_forall fun q h3 hq => ⟨hq, ?_⟩))
    set D' := projF hG S (q.2 - H) with hD'
    have h3' : ‖D'‖ < min ((ts - t) / 2 / (C₁ + 1)) ((ts - t) / 2 * ε / (C₂ + 1)) := h3
    have e : projF hG S q.2 = H + D' := by
      rw [hD', map_sub, projF_of_mem hH]; abel
    have hmem : ∀ ν x, (H + D') ν x ∈ G.lieC := fun ν x => by rw [← e]; exact (JacZ.projC hG (q.2 ν x)).2
    have k1 : C₁ * ‖D'‖ ≤ (ts - t) / 2 := by
      have h4 := (lt_div_iff₀ (by positivity : 0 < C₁ + 1)).1 (h3'.trans_le (min_le_left _ _))
      linarith only [h4, norm_nonneg D']
    have k2 : C₂ * ‖D'‖ ≤ (ts - t) / 2 * ε := by
      have h4 := (lt_div_iff₀ (by positivity : 0 < C₂ + 1)).1 (h3'.trans_le (min_le_right _ _))
      linarith only [h4, norm_nonneg D']
    have h5 := (he q.1 hq).dom (H + D') hmem ((t + ts) / 2) (by linarith only [ht]) ((h1.add (hb₁ D')).mono_h (by linarith only [k1]))
      ((h2.add (hb₂ D')).mono_h (by linarith only [k2]))
    have e1 : moveForm hG (oldSeq S n) W q.2 = cutForm W (H + D') := by rw [← e]; rfl
    have e2 : moveForm hG (oldSeq S n) W (H + D') = cutForm W (H + D') := moveForm_of_mem hmem
    refine ⟨by rw [e1]; exact h5.1, ?_⟩
    have h6 := h5.2.1
    unfold MoveBase.triple boundaryTriple at h6
    unfold boundaryTriple
    rw [e2] at h6
    rw [e1]
    exact h6
  refine HolomorphicAlongFamilies.analyticAt_comp (hB.holomorphicAlong X hX F p)
    (ψ := fun q : E × Form1 N (SequenceAverages.N0 S) =>
      boundaryTriple (S := oldSeq S n) hG U₀ (A q.1) (D q.1) W (B.support X) (geo.boundaryBondsIn Sd (B.support X)) (r q.1) (h q.1) q.2) ?_ ?_
  · exact hs.mono fun q hq => (analyticAt_boundaryTriple_family (S := oldSeq S n) K hSq hG (hA _ hq.1) (hD _ hq.1) (hr _ hq.1) (hh _ hq.1) hq.2.1 (B.support X)
      (he _ hq.1).support (he _ hq.1).field).differentiableAt
  · refine hs.mono fun q hq => ⟨hq.2.2, ?_, ?_, ?_⟩
    · have hsm := hq.2.1
      have hexp : ∀ (M : Form1 N (SequenceAverages.N0 S)), (∀ ν x, M ν x ∈ G.lieC) → ∀ ν x, expU (Complex.I • (aC (oldSeq S n) • M) ν x) ∈ G.complexified :=
        fun M hM ν x => expU_mem_complexified hG ((GaugeGroup.lieCSubmodule hG).smul_mem _ (hM ν x))
      have hmem : ∀ ν x, moveC (moveC U₀ (aC (oldSeq S n) • A q.1)) (aC (oldSeq S n) • moveForm hG (oldSeq S n) W q.2) ν x ∈ G.complexified := fun ν x =>
        G.complexified.mul_mem (hexp _ (fun ν x => (hsm.mem ν x).2) ν x) (G.complexified.mul_mem
          (hexp _ (fun ν x => (hsm.mem ν x).1) ν x) (hle (hsm.gauge ν x)))
      exact fun b => ⟨hmem _ _, (G.lieCSubmodule hG).add_mem (current_mem_lieC (aC (oldSeq S n)) hG hmem _ _) ((he _ hq.1).D_mem _ _)⟩
    · exact fun x => G.complexified.mul_mem (G.complexified.inv_mem (moveGauge_mem_complexified K hSq hq.2.1 (he _ hq.1).support x)) ((he _ hq.1).r_mem x)
    · exact fun i μ x hx => ((hB.domain_admissible X hX F p _ hq.2.2).2 i μ x hx).1

end Function

end CoreLean.WilsonLoop

end
