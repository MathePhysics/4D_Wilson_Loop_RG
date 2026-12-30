module

public import CoreLean.WilsonLoop.Core.WeightFormAverage
public import CoreLean.WilsonLoop.Core.WeightFormGauge

/-!
# The lower bound of the weight of a component from the bounds on cubes

Core, `BALABAN_CORE.tex`, the proof of `prop:lumped-real`, the kernels (K5). On each cube of a fixed side a gauge transformation brings the configurations of the walks near the background `(1, 0, 0, 0)`, where the lower bound `γ₀` is known; the average over the translates of the cube gives
the bound for every function on the outer bonds of the component.

* `ActStep.weightForm_lower_of_cubes`: the lower bound from moves on every cube.
-/

@[expose] public section

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField
open CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)} {κc : Type*} {comp : LBond (TT) → κc} {Yc : κc → Set (Site (SequenceAverages.N0 (TT)))}
  {Φ : Quad (TT) N} {σ : CoordSetting G (r0 (SequenceAverages.hS S) rM) (SequenceAverages.hS S) S.mT S.k n}

/-- **The lower bound of the form of a component from moves on every cube** (Core, the proof of `prop:lumped-real`, the kernels (K5)). Let the form of the unit lattice at the background `Φ` be at least `γ₀`, and let `f` be a function with values in the Lie algebra on the outer bonds of the component `𝒳`. For every translate of
a cube of side `T` which meets the support of `f`, let there be a gauge transformation `u` with values in `G` and a set `Y` such that, for the walks in `Y`, moves of the cost `ε` lead from `Φ` to the transforms `Ψ_ι^u`, and the bonds of the support in the cube have the weighted distance `ℓ₀` from the complement of `Y`.
Then the form at `f` is at least `γ₀ Σ |f(b)|² - (δ + C L^m/T) Σ ‖f(b)‖²`. -/
theorem weightForm_lower_of_cubes (h : A.Bg Sb Φ σ) (h' : A.Bg (bStarO S n) Φ σ) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hcx : G.carrier ≤ G.complexified) {ε : ℝ} (hε : 0 ≤ ε)
    {γ₀ δ : ℝ} (hγ₀ : 0 ≤ γ₀) (hco : ∀ μ ∈ realOn hG (ulpS S mw hmw hC (bStarO S n)), γ₀ * ∑ c, hs2 (μ c) ≤ formB (GB hG ΩD Φ σ (bStarO S n) μ) μ) {ℓ₀ : ℝ}
    (hsm : (2 * Real.exp (-(F.δI / 8 * (ℓ₀ - 2 * diamC (TT) F.RW))) + ε) * (countND F.RW * F.outerC (TT) CD) * (8 * (TT).toContSeq.c1 (1 / 2) (F.δI / 8)) ≤ δ)
    {Ψ : A.outerI Sb → Quad (TT) N} {X : κc} (hΨa : ∀ ι, (A.outerω Sb ι).X ⊆ Yc X → Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ ι))
    {f : LBond (TT) → Mat} (hf : ∀ c, f c ∈ G.lie) (hfX : ∀ c, comp c ≠ X → f c = 0) (hfo : ∀ c ∉ A.outerSet Sb, f c = 0)
    {T m : ℕ} (hT : 0 < T) (hTN : T ≤ SequenceAverages.N0 (TT)) (hm : (TT).Ω (m + 1) = ∅)
    (hcube : ∀ s : Site (SequenceAverages.N0 (TT)), (∃ c, f c ≠ 0 ∧ cm c - s ∈ Cubes.box 0 fun _ ↦ T) →
      ∃ (u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (Y : Set (Site (SequenceAverages.N0 (TT)))), (∀ x, u x ∈ G.carrier) ∧ Y ⊆ Yc X ∧
        (∀ ι, (A.outerω Sb ι).X ⊆ Y → WalkMove A.hD F.RW hG (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X Φ ((Ψ ι).gauge u) ε) ∧
        ∀ c, f c ≠ 0 → cm c - s ∈ (Cubes.box 0 fun _ ↦ T) → ∀ x ∉ Y, ℓ₀ < (TT).dF (cm c) x) :
    γ₀ * ∑ c, hs2 (f c) - (δ + countND F.RW * F.outerC (TT) CD * (32 * ((TT).L : ℝ) ^ m / (F.δI * T)) * (8 * (TT).toContSeq.c1 (1 / 2) (F.δI / 8))) * ∑ c, ‖f c‖ ^ 2 ≤ (A.weightForm Sb comp Yc Ψ f).re := by
  have hh₀ : hs2 (0 : Mat) = 0 := by simp [hs2, ntr]
  refine le_trans (le_of_eq ?_) (A.weightForm_lower_of_translates hγr hSb hΨa hT hTN hm (fun y => γ₀ * hs2 y - δ * ‖y‖ ^ 2) (by simp only [hh₀, norm_zero]; ring) hfX fun s => ?_)
  · rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
    ring
  obtain ⟨fs, hfs⟩ : ∃ fs : LBond (TT) → Mat, fs = fun c => if cm c - s ∈ Cubes.box 0 fun _ ↦ T then f c else 0 := ⟨_, rfl⟩
  have hfs₀ {c} (hc : f c = 0) : fs c = 0 := by rw [hfs]; beta_reduce; rw [hc, ite_self]
  have hfs₁ {c} (hc : fs c ≠ 0) : f c ≠ 0 ∧ cm c - s ∈ Cubes.box 0 fun _ ↦ T := by
    refine ⟨fun h1 => hc (hfs₀ h1), by_contra fun h1 => hc ?_⟩
    rw [hfs]
    exact ite_eq_right h1
  have hfsX (c) (hc : comp c ≠ X) : fs c = 0 := hfs₀ (hfX c hc)
  show ∑ c, (γ₀ * hs2 (if cm c - s ∈ Cubes.box 0 fun _ ↦ T then f c else 0) - δ * ‖if cm c - s ∈ Cubes.box 0 fun _ ↦ T then f c else 0‖ ^ 2) ≤ (A.weightForm Sb comp Yc Ψ fun c => if cm c - s ∈ Cubes.box 0 fun _ ↦ T then f c else 0).re
  rw [← hfs]
  have hsum : ∑ c, (γ₀ * hs2 (if cm c - s ∈ Cubes.box 0 fun _ ↦ T then f c else 0) - δ * ‖if cm c - s ∈ Cubes.box 0 fun _ ↦ T then f c else 0‖ ^ 2) = γ₀ * ∑ c, hs2 (fs c) - δ * ∑ c, ‖fs c‖ ^ 2 := by
    rw [hfs, sum_sub_distrib, ← mul_sum, ← mul_sum]
  rw [hsum]
  by_cases hne : ∃ c, f c ≠ 0 ∧ cm c - s ∈ Cubes.box 0 fun _ ↦ T
  swap
  · have h0 (c) : fs c = 0 := by_contra fun h1 => hne ⟨c, hfs₁ h1⟩
    have h1 : A.weightForm Sb comp Yc Ψ fs = 0 := sum_eq_zero fun c _ => by rw [h0 c, zero_mul]; simp [ntr]
    rw [h1, sum_eq_zero fun c _ => by rw [h0 c, hh₀], sum_eq_zero fun c _ => by rw [h0 c, norm_zero, sq, mul_zero]]
    simp
  obtain ⟨u, Y, hu, hY, hmove, hdist⟩ := hcube s hne
  have hadm (ι) (hι : (A.outerω Sb ι).X ⊆ Yc X) := admissible_QGamXT_gauge hG hcx hu (hΨa ι hι)
  -- the bound at the transformed function
  have hact (c) : (dataKind (N := N) (TT)).act u fs c = Ad (u (cm c)) (fs c) := rfl
  have hAd₀ (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Ad W (0 : Mat) = 0 := by simp only [Ad, mul_zero, zero_mul]
  have h3 := A.weightForm_lower_of_support (comp := comp) (Yc := Yc) (Ψ := fun ι => (Ψ ι).gauge u) h h' hγr hSb hcx hε (X := X) (D := {c | fs c ≠ 0}) (Y := Y)
    (fun c hc => by_contra fun h1 => hc (hfsX c h1)) hY hadm hmove (fun c hc x hx => hdist c (hfs₁ hc).1 (hfs₁ hc).2 x hx) hγ₀ hco hsm (f := (dataKind (TT)).act u fs)
    (fun c => by
      rw [hact]
      refine G.Ad_mem_lie (hu _) ?_
      rw [hfs]
      beta_reduce
      split_ifs
      exacts [hf c, G.zero_mem_lie])
    (fun c hc => by rw [hact, not_not.1 hc, hAd₀])
    (funext fun c => by
      rw [restr_apply]
      by_cases hc : c ∈ A.outerSet Sb
      · exact ite_eq_left hc
      · rw [ite_eq_right hc, hact, hfs₀ (hfo c hc), hAd₀])
  rw [A.weightForm_gauge hγr hSb hcx hu (fun ι hι => ⟨hΨa ι hι, hadm ι hι⟩) hfsX] at h3
  refine le_trans (le_of_eq ?_) h3
  congr 2
  · refine sum_congr rfl fun c _ => ?_
    rw [hact, ← hs_sq, ← hs_sq, GaugeGroup.hs_Ad (hu _)]
  · refine sum_congr rfl fun c _ => ?_
    rw [hact, SmallPlaquettes.norm_Ad_unitary G (hu _)]

end ActStep

end CoreLean.WalkFamilies

end
