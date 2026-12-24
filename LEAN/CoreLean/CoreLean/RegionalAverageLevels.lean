module

public import CoreLean.RegionalAverageInputs
public import CoreLean.RegionalAverageConsequences

@[expose] public section

/-! The row chart from scaled local plaquettes and the actual relative field. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks RegularAverages AxialStraightLattice
  BoxGeometry LatticePaths LatticeKappa RelativeAverage SequenceOperators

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
  fun l => MultiscaleAverages.Mpow (h[S]) (SeqDom.mT S) (SeqDom.k S) (fun _ => True)
    (fun W : GLN => LogM (W : Mat)) U l

/-- The three conclusions for an actual row of the averaging recursion. -/
def RegionalAverageLevelsLie (G : GaugeGroup N) (S : SeqDom) (U : Cfg[S])
    (j : ℕ) (y : Fine[S]) (hy : InLat S.L j y) (μ : Fin 4) (e : ℝ) : Prop :=
  (∀ x : Fine[S], Wlev S U j y hy x ∈ G.complexified ∧
    ∀ Z : Mat, ‖Ad (Wlev S U j y hy x) Z‖ ≤ 2*‖Z‖ ∧
      ‖Ad (Wlev S U j y hy x)⁻¹ Z‖ ≤ 2*‖Z‖) ∧
  SFAnalytic.AveragingBoxesGood (base[S,j,hy]) j μ (M[S,U]) ∧
  Nonempty {d : RelativeAverage.RegionalLevelData (base[S,j,hy]) j μ (M[S,U]) e //
    (∀ l < j, IsGField G (d.reference l)) ∧
    (∀ l < j, ∀ i x, d.relative l i x ∈ G.lieC)}

/-- Enlarge the common level cutoff without changing the fields in the chart. -/
private def regionalLevelData_weaken {h m k j : ℕ} {μ : Fin 4} {e e' : ℝ}
    {base : ∀ l, Site (MultiscaleAverages.nn h m k l)}
    {V : ∀ l, Config N (MultiscaleAverages.nn h m k l)}
    (d : RegionalLevelData base j μ V e) (he : e ≤ e') :
    RegionalLevelData base j μ V e' where
  reference := d.reference
  relative := d.relative
  curvature := d.curvature
  size := d.size
  isGaugeField := d.isGaugeField
  agrees := d.agrees
  boxBounds := d.boxBounds
  small l hl := by
    obtain ⟨hC,hA,h₀⟩ := d.small l hl
    exact ⟨hC,hA,h₀.trans (mul_le_mul_of_nonneg_right he (by positivity))⟩

theorem regional_average_levels_zero (G : GaugeGroup N) (S : SeqDom) (U : Cfg[S])
    (y : Fine[S]) (hy : InLat S.L 0 y) (μ : Fin 4) (e : ℝ) :
    RegionalAverageLevelsLie G S U 0 y hy μ e := by
  refine ⟨fun x => ?_,fun l hl => (Nat.not_lt_zero l hl).elim,
    ⟨⟨RelativeAverage.RegionalLevelData.zero _ μ _ e,fun l hl => (Nat.not_lt_zero l hl).elim,
      fun l hl => (Nat.not_lt_zero l hl).elim⟩⟩⟩
  simp only [Wlev,RelativeAverage.WB,_root_.inv_one,CoreLean.Ad_one]
  exact ⟨one_mem _,fun Z => ⟨by linarith [norm_nonneg Z],by linarith [norm_nonneg Z]⟩⟩

/-- The regional level data, principal logarithm charts, and transport
bounds follow from the scaled plaquettes of the fine averaging row.
The fine variation is only read on bonds of the specified region. -/
theorem regional_average_levels_lie_of_scaled_plaquettes
    (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (G : GaugeGroup N) (hGc : IsClosed G.mats) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, h[S] = h₀ →
      (∀ l, 4*h[S]+4 ≤ sites[S] l) → G.carrier ≤ G.complexified →
      ∀ (j : ℕ) (y : Fine[S]) (hy : InLat S.L j y), j ≤ S.k → ∀ μ : Fin 4,
      ∀ (D : Set (Fine[S])) (U₀ U : Cfg[S]) (Y : Form[S]) (α₀ α₁ : ℝ),
      IsGField G U₀ → (∀ i x, Y i x ∈ G.lieC) →
      0 ≤ α₀ → α₀ ≤ c → RegionalScaledPlaquettes S j y μ U₀ α₀ →
      0 ≤ α₁ → α₁*S.L < c →
      (∀ i x, x ∈ bondsOf D i → x ∈ S.toDomSeq.Ω (j-1) →
        x + unit _ i ∈ S.toDomSeq.Ω (j-1) →
        (S.L : ℝ)^(j-1) * ‖Y i x‖ ≤ α₁) →
      (∀ i x, x ∈ bondsOf D i → U i x = AverageHolo.moveC U₀ Y i x) →
      (0 < j → ∀ z, Rg (h[S]) j μ 0 z →
        let x := y + fun σ => (z σ : ZMod (SequenceAverages.N0 S))
        x ∈ S.toDomSeq.Ω (j-1) ∧ x ∈ D) →
      RegionalAverageLevelsLie G S U j y hy μ ε := by
  obtain ⟨cP,hcP,hP⟩ := regional_reference_boxes_of_scaled_plaquettes G hGc (NeZero.pos N)
  obtain ⟨cF,C₁,hcF,hC₁,hF⟩ := regional_fluctuations_of_reference_boxes G hGc h₀ hh₀
  obtain ⟨eA,heA,hGood⟩ := regional_average_boxes_good (N := N) h₀
  obtain ⟨eT,heT,hTr⟩ := regional_average_transport G hGc h₀ hh₀
  let e := min ε (min eA eT)
  have he : 0 < e := lt_min hε (lt_min heA heT)
  have heε : e ≤ ε := min_le_left _ _
  have heA' : e ≤ eA := (min_le_right _ _).trans (min_le_left _ _)
  have heT' : e ≤ eT := (min_le_right _ _).trans (min_le_right _ _)
  let t := min cF (e/(4*C₁+5))
  have hden : 0 < 4*C₁+5 := by positivity
  have ht : 0 < t := lt_min hcF (div_pos he hden)
  have htF : t ≤ cF := min_le_left _ _
  have htE : (4*C₁+5)*t ≤ e := by
    have h := (le_div_iff₀ hden).1 (min_le_right cF (e/(4*C₁+5)))
    rwa [mul_comm] at h
  let c := min cP (t/2)
  have hc : 0 < c := lt_min hcP (by positivity)
  have hcP' : c ≤ cP := min_le_left _ _
  have hct : c ≤ t/2 := min_le_right _ _
  refine ⟨c,hc,?_⟩
  intro S hSame hn hGG j y hy hj μ D U₀ U Y α₀ α₁ hU₀ hY hα₀ hα₀c hPla hα₁ hα₁c hVal hMove hRegion
  subst h₀
  by_cases hz : j = 0
  · subst j
    exact regional_average_levels_zero G S U y hy μ ε
  have hj₀ : 0 < j := Nat.pos_of_ne_zero hz
  have hαt : 2*α₀ ≤ t := by linarith only [hα₀c.trans hct]
  let a (l : ℕ) := 2*(α₀*regionalPlaquetteScale (h[S]) ^ (j-l))
  let b (l : ℕ) := (4*C₁+4)*t*((((2*h[S]+1 : ℕ) : ℝ)^(j-l))⁻¹)
  have ha (l : ℕ) (_ : l < j) : 0 ≤ a l ∧
      a l ≤ t*((((2*h[S]+1 : ℕ) : ℝ)^(j-l))⁻¹) := by
    have h := regionalPlaquetteScale_pow_le (h[S]) (j-l)
    refine ⟨by dsimp only [a,regionalPlaquetteScale]; positivity,?_⟩
    calc
      a l = (2*α₀)*regionalPlaquetteScale (h[S])^(j-l) := by dsimp only [a]; ring
      _ ≤ 2*α₀*((((2*h[S]+1 : ℕ) : ℝ)^(j-l))⁻¹) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hαt (by positivity)
  have hBox := hP S hn j y hy hj μ U₀ hU₀ α₀ hα₀ (hα₀c.trans hcP') hPla
  obtain ⟨F,X,hFX,hFamily,hX,hXnorm⟩ :=
    regional_fine_moves_family G S hj₀ y hy μ D U₀ U Y hα₁ hY hVal hMove (hRegion hj₀)
  have hXsmall : ‖X‖ < t * ((((2*h[S]+1 : ℕ) : ℝ)^j)⁻¹) := by
    apply hXnorm.trans_lt
    apply mul_lt_mul_of_pos_right _ (by positivity)
    exact hα₁c.trans_le (hct.trans (by linarith only [ht]))
  obtain ⟨A,hA,hAB⟩ := hF S rfl hn j y hy hj μ U₀ hU₀ a t ht htF ha hBox F hFamily X hX hXsmall
  rw [hFX] at hAB
  let V := VBchain (h[S]) S.mT S.k G U₀
  have hV : ∀ l, IsGField G (V l) := VBchain_mem (h[S]) S.mT S.k G hGc U₀ hU₀
  let d : RegionalLevelData (base[S,j,hy]) j μ (M[S,U]) e := {
    reference := V
    relative := A
    curvature := a
    size := b
    isGaugeField := fun l => (hV l).gauge
    agrees := fun l hl i z hz => (hAB l hl i z hz).1
    boxBounds := fun l hl i z hz => ⟨hBox l hl i z hz,fun ν w hw => by
      obtain ⟨w',hLat,h₀,h₁,rfl⟩ := RelativeAverage.box_site (hn l) ((base[S,j,hy]) l)
        hz.1 hz.2.1 hz.2.2 hw
      exact (hAB l hl ν w' ⟨hLat,h₀,h₁⟩).2⟩
    small := fun l hl => by
      have hb : 0 ≤ b l := by dsimp only [b]; positivity
      refine ⟨(ha l hl).1,hb,?_⟩
      calc
        a l+b l ≤ t*((((2*h[S]+1 : ℕ) : ℝ)^(j-l))⁻¹)+b l := add_le_add (ha l hl).2 le_rfl
        _ = (4*C₁+5)*t*((((2*h[S]+1 : ℕ) : ℝ)^(j-l))⁻¹) := by dsimp only [b]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right htE (by positivity) }
  have hGood' := hGood μ hn (regionalLevelData_weaken d heA')
  have hTr' := hTr S rfl hn hGG U j y hy hj μ (regionalLevelData_weaken d heT') hV (fun l _ => hA l)
  exact ⟨hTr',hGood',⟨⟨regionalLevelData_weaken d heε,fun l _ => hV l,
    fun l _ => hA l⟩⟩⟩

end CoreLean.SFBounds

end
