module

public import CoreLean.RegionalAverageScaled

@[expose] public section

/-! Lie-valued relative forms along a row of the actual averaging recursion. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks RegularAverages AxialStraightLattice
  BoxGeometry LatticeKappa LatticePaths RelativeAverage

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "h[" S "]" => SequenceAverages.hS S
local notation "sites[" S "]" => MultiscaleAverages.nn (h[S]) (SeqDom.mT S) (SeqDom.k S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Form[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "base[" S "," j "," hy "]" =>
  LevelsBridge.baseOf (h[S]) (SeqDom.mT S) (SeqDom.k S) (c0Of S hy) j
local notation "M[" S "," U "]" =>
  fun l => MultiscaleAverages.Mpow (h[S]) (SeqDom.mT S) (SeqDom.k S) (fun _ => True) (fun W : GLN => LogM (W : Mat)) U l

/-- Equality of the real and principal means at each reference box. -/
def RegionalReferenceMean (S : SeqDom) (j : ℕ) (μ : Fin 4)
    (base : ∀ l, Site (sites[S] l)) (U : ∀ l, Config N (sites[S] l)) : Prop :=
  ∀ l < j, ∀ ρ x, RB (h[S]) j μ (l+1) x ρ →
    U (l+1) ρ (img (h[S]) (base (l+1)) (l+1) x) =
      avgM (U l) (img (h[S]) (base l) l x) ρ (h[S])

theorem regional_reference_mean_of_boxes (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, h[S] = h → (∀ l, 4*h[S]+4 ≤ sites[S] l) →
      ∀ (j : ℕ) (y : Fine[S]) (hy : InLat S.L j y), j ≤ S.k → ∀ μ : Fin 4,
      ∀ (U₀ : Cfg[S]), IsGField G U₀ → ∀ a : ℕ → ℝ,
      (∀ l < j, 0 ≤ a l ∧ a l ≤ c) →
      RegionalReferenceBoxBounds S j μ (base[S,j,hy]) (VBchain (h[S]) S.mT S.k G U₀) a →
      RegionalReferenceMean S j μ (base[S,j,hy]) (VBchain (h[S]) S.mT S.k G U₀) := by
  classical
  choose ce hce heq using fun ρ : Fin 4 => RelativeAverage.avgM_eq_avgB G hGc h ρ
  let c := Finset.univ.inf' Finset.univ_nonempty ce
  refine ⟨c,(Finset.lt_inf'_iff _).2 fun ρ _ => hce ρ,?_⟩
  intro S hSame hn j y hy hj μ U₀ hU₀ a ha hBox l hl ρ x hx
  subst h
  let h := h[S]
  let base := base[S,j,hy]
  let U := VBchain h S.mT S.k G U₀
  have hU : IsGField G (U l) := VBchain_mem h S.mT S.k G hGc U₀ hU₀ l
  have hρ : c ≤ ce ρ := Finset.inf'_le _ (Finset.mem_univ ρ)
  have h := heq ρ (U l) hU (hn l) (img h (base l) l x) (a l) (ha l hl).1
    ((ha l hl).2.trans hρ) (hBox l hl ρ x hx)
  dsimp only [U,VBchain]
  rw [regional_average_up S hy hj l hl x hx.1]
  exact h.symm

/-- The input link equalities on the fine part of a row. -/
def RegionalFineMoves (S : SeqDom) (j : ℕ) (μ : Fin 4)
    (base : ∀ l, Site (sites[S] l)) (U V : Cfg[S]) (X : Form[S]) : Prop :=
  ∀ i z, RB (h[S]) j μ 0 z i →
    V i (img (h[S]) (base 0) 0 z) = AverageHolo.moveC U X i (img (h[S]) (base 0) 0 z)

/-- The actual perturbed levels have small Lie-valued relative forms
when the reference boxes have a scaled plaquette bound. -/
theorem regional_fluctuations_of_reference_boxes (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ t₀ C₁ : ℝ, 0 < t₀ ∧ 0 ≤ C₁ ∧ ∀ S : SeqDom, h[S] = h →
      (∀ l, 4*h[S]+4 ≤ sites[S] l) →
      ∀ (j : ℕ) (y : Fine[S]) (hy : InLat S.L j y), j ≤ S.k → ∀ μ : Fin 4,
      ∀ (U₀ : Cfg[S]), IsGField G U₀ →
      ∀ (a : ℕ → ℝ) (t : ℝ), 0 < t → t ≤ t₀ →
      (∀ l < j, 0 ≤ a l ∧ a l ≤ t * ((((2*h+1 : ℕ) : ℝ)^(j-l))⁻¹)) →
      RegionalReferenceBoxBounds S j μ (base[S,j,hy]) (VBchain (h[S]) S.mT S.k G U₀) a →
      ∀ (F : Form[S] → Cfg[S]), (∀ X, RegionalFineMoves S j μ (base[S,j,hy]) U₀ (F X) X) →
      ∀ (X : Form[S]), (∀ i z, X i z ∈ G.lieC) → ‖X‖ < t * ((((2*h+1 : ℕ) : ℝ)^j)⁻¹) →
      ∃ A : ∀ l, Form1 N (sites[S] l),
        (∀ l i x, A l i x ∈ G.lieC) ∧
        ∀ l < j, ∀ i z, RB (h[S]) j μ l z i →
          (M[S,F X]) l i (img (h[S]) ((base[S,j,hy]) l) l z) =
            AverageHolo.moveC (VBchain (h[S]) S.mT S.k G U₀ l) (A l) i (img (h[S]) ((base[S,j,hy]) l) l z) ∧
          ‖A l i (img (h[S]) ((base[S,j,hy]) l) l z)‖ ≤ (4*C₁+4)*t*
            ((((2*h+1 : ℕ) : ℝ)^(j-l))⁻¹) := by
  classical
  obtain ⟨cG,CG,C₁,hcG,hCG,hC₁,hfl⟩ := RelativeAverage.fluct_lieC_from_data G hGc h hh
  obtain ⟨cM,hcM,hChooseMean⟩ := regional_reference_mean_of_boxes G hGc h
  let t₀ := min cG (min cM (1/(3*(CG+1))))
  have ht₀ : 0 < t₀ := lt_min hcG (lt_min hcM (by positivity))
  refine ⟨t₀,C₁,ht₀,hC₁,?_⟩
  intro S hSame hn j y hy hj μ U₀ hU₀ a t ht htt ha hBox F hF X hX hXs
  have htG : t ≤ cG := htt.trans (min_le_left _ _)
  have htM : t ≤ cM := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCGt : CG*(t+2*t) ≤ 1 := by
    have hb : t ≤ 1/(3*(CG+1)) := htt.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hb' := (le_div_iff₀ (show 0 < 3*(CG+1) by positivity)).1 hb
    nlinarith only [hb',ht.le]
  have hL : (1 : ℝ) ≤ ((2*h+1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2*h+1 by omega)
  have haM (l : ℕ) (hl : l < j) : 0 ≤ a l ∧ a l ≤ cM :=
    ⟨(ha l hl).1,((ha l hl).2.trans
      (mul_le_of_le_one_right ht.le (inv_le_one_of_one_le₀ (one_le_pow₀ hL)))).trans htM⟩
  have hMean := hChooseMean S hSame hn j y hy hj μ U₀ hU₀ a haM hBox
  subst h
  let h := h[S]
  let base := base[S,j,hy]
  let V := VBchain h S.mT S.k G U₀
  let W (A : Form[S]) := M[S,F A]
  have hUp (l : ℕ) (hl : l < j) (x : Fin 4 → ℤ) (hx : Lat (Lz h) (l+1) x) :
      MultiscaleAverages.up h S.mT S.k l (img h (base (l+1)) (l+1) x) =
        img h (base l) l x := regional_average_up S hy hj l hl x hx
  have hV : ∀ l, IsGField G (V l) := VBchain_mem h S.mT S.k G hGc U₀ hU₀
  have hData (l : ℕ) (hl : l < j) (ρ : Fin 4) (x : Fin 4 → ℤ)
      (hx : Lat (Lz h) (l+1) x)
      (hx₀ : Rg h j μ (l+1) x) (hx₁ : Rg h j μ (l+1) (x + Lz h^(l+1) • Pi.single ρ 1)) :
      (∀ i k z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) i k z →
        hs ((plaq (V l) i k z : Mat)-1) ≤ a l) ∧
      V (l+1) ρ (img h (base (l+1)) (l+1) x) = avgM (V l) (img h (base l) l x) ρ h ∧
      ∀ A : Form[S], W A (l+1) ρ (img h (base (l+1)) (l+1) x) =
          avgM (W A l) (img h (base l) l x) ρ h ∧
        BchainV h S.mT S.k V A (l+1) ρ (img h (base (l+1)) (l+1) x) =
          relLog (V l) (BchainV h S.mT S.k V A l) (img h (base l) l x) ρ h := by
    refine ⟨hBox l hl ρ x ⟨hx,hx₀,hx₁⟩,hMean l hl ρ x ⟨hx,hx₀,hx₁⟩,?_⟩
    intro A
    exact ⟨LevelsBridge.mpow_level h S.mT S.k _ (c0Of S hy) j l hl (hl.trans_le hj) ρ x hx,
      by simp only [BchainV,hUp l hl x hx]⟩
  have hGauge (l : ℕ) (hl : l < j) (x : Fin 4 → ℤ) (hx : Lat (Lz h) (l+1) x)
      (_ : Rg h j μ (l+1) x) (A : Form[S]) :
      gchainV h S.mT S.k V A (l+1) (img h (base (l+1)) (l+1) x) =
        gchainV h S.mT S.k V A l (img h (base l) l x) *
          siteFactor (V l) (BchainV h S.mT S.k V A l) (img h (base l) l x) h := by
    simp only [gchainV,hUp l hl x hx]
  have hRep (l : ℕ) (hl : l ≤ j) (i : Fin 4) (z : Fin 4 → ℤ) (hz : RB h j μ l z i) :
      ∃ A ∈ G.lieC, W X l i (img h (base l) l z) = AverageHolo.moveC (V l) (fun _ _ => A) i (img h (base l) l z) ∧
        ‖A‖ ≤ (4*C₁+4)*t*((((2*h+1 : ℕ) : ℝ)^(j-l))⁻¹) :=
    hfl j μ (sites[S]) hn base V (BchainV h S.mT S.k V) (gchainV h S.mT S.k V)
      W a t t hV hData hGauge (fun _ _ => rfl)
      (fun A i z hz₀ hz₁ hz₂ => ⟨hF A i z ⟨hz₀,hz₁,hz₂⟩,rfl⟩)
      ha ht ht.le htG htG hCGt l hl i z hz.1 hz.2.1 hz.2.2 X hX hXs
  let e (l : ℕ) := (4*C₁+4)*t*((((2*h+1 : ℕ) : ℝ)^(j-l))⁻¹)
  let A (l : ℕ) (i : Fin 4) (x : Site (sites[S] l)) : Mat :=
    if h : ∃ Z ∈ G.lieC, W X l i x = expU (Complex.I • Z) * V l i x ∧ ‖Z‖ ≤ e l
    then h.choose else 0
  refine ⟨A,?_,?_⟩
  · intro l i x
    dsimp only [A]
    split_ifs with hp
    · exact hp.choose_spec.1
    · exact GaugeGroup.lie_subset_lieC G.zero_mem_lie
  · intro l hl i z hz
    have hr : ∃ Z ∈ G.lieC, W X l i (img h (base l) l z) = expU (Complex.I • Z) *
        V l i (img h (base l) l z) ∧ ‖Z‖ ≤ e l := hRep l hl.le i z hz
    change W X l i (img h (base l) l z) = AverageHolo.moveC (V l) (A l) i (img h (base l) l z) ∧
      ‖A l i (img h (base l) l z)‖ ≤ e l
    simp only [A,dite_eq_left hr,AverageHolo.moveC]
    exact hr.choose_spec.2

end CoreLean.SFBounds

end
