module

public import CoreLean.WilsonLoop.Core.StepPotentialForm

@[expose] public section

/-!
# The potential of a step in the invariance and in the outer potentials

Core, `prop:inner-pairs`, `eq:outer-potentials`. The potential `stepArgPot` of a domain `Y'` occurs in the inner integral, in the form of `def:fluctuation-data`(ii)
(`isPot_stepArgPot`), and in the outer potentials, at the inner field zero. At this field the quadratic part of the localised action vanishes, and the bound is
`E₀ε°_V e^{-4κd/5}`.

* `IsArgPotential.mono_bonds`: fewer bonds for the inner field.
* `isArgPotential_layerArgPot_zero`: the localised action at the outer field.
* `isArgPotential_stepArgPot_zero`: the potential of a step at the outer field, with its bound.
* `exists_isArgPotential_stepArgPot`: the potential of a step at the inner fields, with some bound; this gives the invariance `PotInvariant`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedUnit
  RetainedGauge RetainedSmallField RetainedVariational WalkFamilies

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

section Mono

variable {S : SeqDom} {n j : ℕ} {Y D : Finset (Site (SequenceAverages.N0 S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {An : Finset (Site (SequenceAverages.N0 S))}
  {f : ScaleForms N (SequenceAverages.N0 S)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 S) j)} {R R' : Set (Bd S n)} {t : ℝ} {V : RepArgs N (SequenceAverages.N0 S) j → Fd N S n → ℂ} {b : ℝ}

/-- **A potential of the arguments** is one for the inner fields on fewer bonds. -/
theorem IsArgPotential.mono_bonds (h : IsArgPotential hG Y D Rb An f 𝒟 R t V b) (hR : R' ⊆ R) : IsArgPotential hG Y D Rb An f 𝒟 R' t V b := by
  have hs : ∀ B, B ∈ SmallFd G R' t → B ∈ SmallFd G R t := fun B hB => ⟨hB.1, fun μ y hy => hB.2.1 μ y fun h' => hy (hR h'), hB.2.2⟩
  exact ⟨fun x₀ O hO h₀ hz B hB => h.holo x₀ O hO h₀ hz B (hs B hB), fun x hx h1 h2 => (h.cont x hx h1 h2).mono hs, fun x hx h1 h2 B hB => h.norm_le x hx h1 h2 B (hs B hB),
    fun x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 B hB => h.rel x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 B (hs B hB)⟩

end Mono

variable [NeZero N] {j : ℕ} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {Y₀ D₀ : Finset (Site (SequenceAverages.N0 𝒢.S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 𝒢.S))} {An : Finset (Site (SequenceAverages.N0 𝒢.S))}
  {fl : ScaleForms N (SequenceAverages.N0 𝒢.S)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 𝒢.S) j)} {t n' γ₀ t₁ tout : ℝ}

/-- **The localised action at the outer field**: the quadratic part of `def:fluctuation-data`(ii) vanishes at the inner field zero. -/
theorem isArgPotential_layerArgPot_zero {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
    (hbs : 𝒢.bs = bStarO 𝒢.S n) (hle : G.carrier ≤ G.complexified) (hM : 1 ≤ 𝒢.S.mM) (hM6 : 6 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM) (hκ : 1 ≤ κ)
    (hE : 1 ≤ E₀) (ht : 0 < t) (hn : 0 < n') (hγ : 0 < γ₀) (hs : t + n' + γ₀ ≤ 𝔫.cly) (hC : 0 < 𝔫.C₁₀) (hεf : 0 < 𝔫.εf) (ht₁ : 0 < t₁) (htout : 0 < tout)
    {Y : Finset (scaleGrid 𝒢.S n).Idx} (hT : ReadsClass 𝒢 𝒞.T (gset 𝒢.S n Y) 𝒟) (hY : 𝒢.YMeets (gset 𝒢.S n Y)) {a : RepArgs N (SequenceAverages.N0 𝒢.S) j → 𝒢.Fld} {R : Set (Bd 𝒢.S n)}
    (h : IsLayerArg (𝒢 := 𝒢) (gset 𝒢.S n Y) t n' γ₀ 𝒞.g 𝔫.εf Y₀ D₀ Rb An fl 𝒟 a R t₁)
    (ha0 : ∀ x ∈ 𝒟, ∀ μ y, (μ, y) ∉ S₀ 𝒢.S n 𝒢.bs Y → a x μ y = 0) (hat : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ μ y, ‖a x μ y‖ ≤ tout) :
    IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 ∅ t₁ (layerArgPot 𝒱 𝒞 (gset 𝒢.S n Y) a)
      (E₀ * outerPotentialConst 𝔫 ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) t₁ tout * Real.exp (-(4 / 5) * κ * dn Y)) := by
  obtain ⟨b, hb⟩ := exists_isArgPotential_layerArgPot (𝒱 := 𝒱) hbs hle hM ht hn hγ hs hC.le hεf.le hT hY h
  have h0 := hb.mono_bonds (Set.empty_subset R)
  refine ⟨h0.holo, h0.cont, fun x k1 k2 k3 B hB => ?_, h0.rel⟩
  have hB0 : ∀ μ y, B μ y = 0 := fun μ y => hB.2.1 μ y (Set.notMem_empty _)
  have hB' : B ∈ SmallFd G R t₁ := ⟨hB.1, fun μ y _ => hB0 μ y, hB.2.2⟩
  have hr := IsStepArg.layerRep hle ht.le k2 k3 (h.arg _ k1 k2 k3)
  have hW := (((𝒱.clauses 𝒢).2.2.2.1 hbs 𝒞 t n' γ₀ ht hn hγ hs _ hY).1 _ _ _ _ _ _ hr (hT _ k1 k2 k3) _ (h.fld _ k1 k2 k3 B hB')).1
  obtain ⟨Qf, V'', e, -, hV⟩ := hW.outer_form hM6 hκ hE hC hεf ht₁ htout (fun μ y => (hB.2.2 μ y).le) (hat _ k1 k2 k3) (fun μ y _ => hB0 μ y) (ha0 _ k1)
  have e1 : ∑ b, ∑ b', Qf b b' (B b.1 b.2) (B b'.1 b'.2) = 0 := Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun b' _ => by
    rw [hB0 b'.1 b'.2, map_zero]
  rw [e1, mul_zero, zero_add] at e
  exact (congrArg norm e).trans_le hV

variable {rM : ℝ} {F : WalkNums} {hj : n < 𝒢.S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
  {γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
  {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {O : StepObjs hG rM F (S := 𝒢.S) hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {Λ₀ : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {a : Finset (scaleGrid 𝒢.S n).Idx → RepArgs N (SequenceAverages.N0 𝒢.S) j → 𝒢.Fld}
  {T : Finset (FinerIdx hj.le)} {f : FinerIdx hj.le → Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ}
  {hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)} {w : Site (SequenceAverages.N0 𝒢.S) → ℝ} {ι : Type*} {Tb : Finset ι}
  {τ : RepArgs N (SequenceAverages.N0 𝒢.S) j → ι → BoundaryTerm N 𝒢.S n hj.le} {R : Set (Bd 𝒢.S n)} {Y : Finset (scaleGrid 𝒢.S n).Idx} {b₃ b₄ b₅ : ℝ}

/-- **The potential of a step is a potential of the arguments**, at the inner fields on the bonds of `R`. -/
theorem exists_isArgPotential_stepArgPot (hbs : 𝒢.bs = bStarO 𝒢.S n) (hle : G.carrier ≤ G.complexified) (hM : 1 ≤ 𝒢.S.mM)
    (ht : 0 < t) (hn : 0 < n') (hγ : 0 < γ₀) (hs : t + n' + γ₀ ≤ 𝔫.cly) (hC₁₀ : 0 ≤ 𝔫.C₁₀) (hεf : 0 ≤ 𝔫.εf) (hΛ₀ : gset 𝒢.S (n + 1) Λ₀ = 𝒢.Λ)
    (hT₀ : Meets Λ₀ Y → ReadsClass 𝒢 𝒞.T (gset 𝒢.S n Y) 𝒟)
    (h : Meets Λ₀ Y → IsLayerArg (𝒢 := 𝒢) (gset 𝒢.S n Y) t n' γ₀ 𝒞.g 𝔫.εf Y₀ D₀ Rb An fl 𝒟 (a Y) R t₁)
    (h₃ : IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 R t₁ (fun x B => layerPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + a Y x) T
      (fun i => pairFn hG (quadPair (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x)) (f i))
      (fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩) Y) b₃)
    (h₄ : IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 R t₁ (fun x B => weightedPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + a Y x) w Y) b₄)
    (h₅ : IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 R t₁ (fun x B => boundaryPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + a Y x) Tb (τ x) Y) b₅) :
    ∃ b, IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 R t₁ (fun x B => stepArgPot 𝒱 𝒞 O Λ₀ a T f hT w Tb τ x Y B) b := by
  by_cases hm : Meets Λ₀ Y
  · have hYm : 𝒢.YMeets (gset 𝒢.S n Y) := ⟨isLocDomain_gset 𝒢.step.lt_k.le hm.1, hm.2.mono (Set.inter_subset_inter_right _ hΛ₀.subset)⟩
    obtain ⟨b, hb⟩ := exists_isArgPotential_layerArgPot (𝒱 := 𝒱) hbs hle hM ht hn hγ hs hC₁₀ hεf (hT₀ hm) hYm (h hm)
    exact ⟨_, isArgPotential_stepArgPot (abs_nonneg b) (fun _ => hb.mono subset_rfl (le_abs_self b)) h₃ h₄ h₅⟩
  · exact ⟨_, isArgPotential_stepArgPot le_rfl (fun h' => absurd h' hm) h₃ h₄ h₅⟩

/-- **The potential of a step at the outer field** (`eq:outer-potentials`), with the bound `(E₀ε°_V + ε₁)e^{-4κd/5}`. -/
theorem isArgPotential_stepArgPot_zero (hbs : 𝒢.bs = bStarO 𝒢.S n) (hle : G.carrier ≤ G.complexified) (hM : 1 ≤ 𝒢.S.mM)
    (hM6 : 6 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM) (hκ : 1 ≤ κ) (hE₁ : 1 ≤ E₀) (ht : 0 < t) (hn : 0 < n') (hγ : 0 < γ₀) (hs : t + n' + γ₀ ≤ 𝔫.cly) (hC₁₀ : 0 < 𝔫.C₁₀) (hεf : 0 < 𝔫.εf)
    (hΛ₀ : gset 𝒢.S (n + 1) Λ₀ = 𝒢.Λ) (ht₁ : 0 < t₁) (htout : 0 < tout)
    (hT₀ : Meets Λ₀ Y → ReadsClass 𝒢 𝒞.T (gset 𝒢.S n Y) 𝒟)
    (h : Meets Λ₀ Y → IsLayerArg (𝒢 := 𝒢) (gset 𝒢.S n Y) t n' γ₀ 𝒞.g 𝔫.εf Y₀ D₀ Rb An fl 𝒟 (a Y) R t₁)
    (ha0 : ∀ x ∈ 𝒟, ∀ μ y, (μ, y) ∉ S₀ 𝒢.S n 𝒢.bs Y → a Y x μ y = 0) (hat : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ μ y, ‖a Y x μ y‖ ≤ tout)
    (h₃ : IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 R t₁ (fun x B => layerPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + a Y x) T
      (fun i => pairFn hG (quadPair (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x)) (f i))
      (fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩) Y) b₃)
    (h₄ : IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 R t₁ (fun x B => weightedPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + a Y x) w Y) b₄)
    (h₅ : IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 R t₁ (fun x B => boundaryPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + a Y x) Tb (τ x) Y) b₅)
    {ε₁ : ℝ} (hb : b₃ + b₄ + b₅ ≤ ε₁ * Real.exp (-(4 / 5) * κ * dn Y)) :
    IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 ∅ t₁ (fun x B => stepArgPot 𝒱 𝒞 O Λ₀ a T f hT w Tb τ x Y B)
      ((E₀ * outerPotentialConst 𝔫 ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) t₁ tout + ε₁) * Real.exp (-(4 / 5) * κ * dn Y)) := by
  have hc : 0 ≤ outerPotentialConst 𝔫 ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) t₁ tout := by
    unfold outerPotentialConst
    positivity
  have h0 : 0 ≤ E₀ * outerPotentialConst 𝔫 ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) t₁ tout * Real.exp (-(4 / 5) * κ * dn Y) := mul_nonneg (mul_nonneg (zero_le_one.trans hE₁) hc) (Real.exp_nonneg _)
  refine (isArgPotential_stepArgPot h0 (fun hm => ?_) (h₃.mono_bonds (Set.empty_subset R)) (h₄.mono_bonds (Set.empty_subset R))
    (h₅.mono_bonds (Set.empty_subset R))).mono subset_rfl ?_
  · exact isArgPotential_layerArgPot_zero hbs hle hM hM6 hκ hE₁ ht hn hγ hs hC₁₀ hεf ht₁ htout (hT₀ hm)
      ⟨isLocDomain_gset 𝒢.step.lt_k.le hm.1, hm.2.mono (Set.inter_subset_inter_right _ hΛ₀.subset)⟩ (h hm) ha0 hat
  · linarith only [hb]

end CoreLean.WilsonLoop

end
