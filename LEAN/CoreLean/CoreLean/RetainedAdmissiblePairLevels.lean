module

public import CoreLean.RetainedAdmissiblePair
public import CoreLean.MovedTransportsII

@[expose] public section

/-! Relative averages over the complex base of an admissible pair. -/

namespace CoreLean.RetainedAdmissiblePair

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths
  LatticeKappa RelativeAverage PairConcrete RetainedGauge SFBounds
  BlockPaths RegularAverages LevelsBridge BoxGeometry AverageHolo NormedSpace AxialStraightLattice
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "LevelN[" S "," j "]" => nn (hS S) (SeqDom.mT S) (SeqDom.k S) j
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Lreal[" h "]" => (((2 * h + 1 : ℕ) : ℝ))

def unitRatioExponent (U V : GLN) : Mat :=
  (1 / Complex.I) • LogM ((U * V⁻¹ : GLN) : Mat)

theorem rawBase_exp (G : GaugeGroup N) {U V : GLN} (hV : V ∈ G.carrier)
    {X Y Z : Mat} {s : ℝ} (hs : 0 ≤ s) (hX : ‖X‖ ≤ s) (hY : ‖Y‖ ≤ s) (hZ : ‖Z‖ ≤ s)
    (hSmall : 1536 * s ≤ 1)
    (hU : U = expU (Complex.I • X) * (expU (Complex.I • Y) * V) * (expU (Complex.I • Z))⁻¹) :
    U = expU (Complex.I • unitRatioExponent U V) * V ∧ ‖unitRatioExponent U V‖ ≤ 6 * s := by
  let l : List Mat := [X, Y, -Ad V Z]
  have hA : ‖-Ad V Z‖ ≤ s := by
    rw [norm_neg, GaugeGroup.opNorm_Ad hV]
    exact hZ
  obtain ⟨B, hExp, hB⟩ := exists_exp_prod l hs
    (by intro W hW; simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hW
        rcases hW with rfl | rfl | rfl <;> assumption)
    (by dsimp only [l, List.length_cons, List.length_nil]; norm_num; linarith)
  have hB' : ‖B‖ ≤ 6 * s := by simpa only [l, List.length_cons, List.length_nil, Nat.cast_ofNat,
    Nat.reduceAdd, mul_assoc, show (2 : ℝ) * 3 = 6 by norm_num] using hB
  have hE : expU (Complex.I • B) =
      expU (Complex.I • X) * (expU (Complex.I • Y) * expU (Complex.I • -Ad V Z)) := by
    apply Units.ext
    simpa only [l, expU_val, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Units.val_mul, mul_one] using hExp
  have hEq : U * V⁻¹ = expU (Complex.I • B) := by
    rw [hU, hE, MeanTransports.expU_I_neg, ← Ad_smul, expU_Ad]
    group
  have hExpEq : unitRatioExponent U V = B := by
    unfold unitRatioExponent
    rw [hEq, expU_val, LogM_exp (by rw [CoreLean.norm_I_smul]; linarith [log_two_gt_eighth])]
    rw [smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
  rw [hExpEq, ← hEq, inv_mul_cancel_right]
  exact ⟨rfl, hB'⟩

/-- The field of the raw base move at each level is measured against the
unchanged, gauge-group-valued reference levels. -/
def rawBaseLevelForm (S : SeqDom) (G : GaugeGroup N) (U₀ : Cfg[S]) (A : Forms[S])
    (j : ℕ) (μ : Fin 4) (x : Site (LevelN[S,j])) : Mat :=
  unitRatioExponent (averaged S (moveC U₀ A) j μ x) (VBchain (hS S) S.mT S.k G U₀ j μ x)

/-- The raw complex base is still a controlled move of the real reference.
The chart stores that move on the exact bonds used by the relative recursion. -/
theorem rawBaseLevelForm_of_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S]) (n : ℕ) (hn : n ≤ S.k)
    (μ₀ : Fin 4) (c : Fin 4 → ℤ) {α t C₂ : ℝ} (hU₀ : IsGField G U₀)
    (ht : 0 ≤ t) (hC₂ : 0 ≤ C₂) (hSmall : 1536 * ((C₂ + 2) * t) ≤ 1)
    (hChart : AdmissibleChartLevels G S U₀ A n μ₀ c α t)
    (hFactors : ∀ j ≤ n, ∀ z, Lat (Lz (hS S)) j z → Rg (hS S) n μ₀ j z →
      ∃ Z : Mat, (admissibleFactorData S .mean U₀ (moveC U₀ A) j).2
        (img (hS S) (baseOf (hS S) S.mT S.k c n j) j z) = expU (Complex.I • Z) ∧
          ‖Z‖ ≤ C₂ * t * (Lreal[hS S] ^ (n - j))⁻¹) :
    ∀ j ≤ n, ∀ μ z, RB (hS S) n μ₀ j z μ →
      let y := img (hS S) (baseOf (hS S) S.mT S.k c n j) j z
      averaged S (moveC U₀ A) j μ y =
        moveC (VBchain (hS S) S.mT S.k G U₀ j) (rawBaseLevelForm S G U₀ A j) μ y ∧
      ‖rawBaseLevelForm S G U₀ A j μ y‖ ≤ 4 * (2 * C₂ + 5) * t * (Lreal[hS S] ^ (n - j))⁻¹ := by
  intro j hj μ z hz y
  let h := hS S
  let base := baseOf h S.mT S.k c n
  let V := VBchain h S.mT S.k G U₀
  let B := BchainV h S.mT S.k V A
  let F := admissibleFactorData S .mean U₀ (moveC U₀ A) j
  let e := (Lreal[h] ^ (n - j))⁻¹
  let s := (C₂ + 2) * t * e
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have he' : e ≤ 1 := by
    have hL : 1 ≤ Lreal[h] := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have hSize : 1536 * s ≤ 1 := by
    have hL := mul_le_of_le_one_right (show 0 ≤ (C₂ + 2) * t by positivity) he'
    dsimp only [s]
    linarith
  obtain ⟨X, hXe, hXn⟩ := hFactors j hj z hz.1 hz.2.1
  let z' := z + Lz h ^ j • Pi.single μ 1
  obtain ⟨Z, hZe, hZn⟩ := hFactors j hj z' (lat_add_smul hz.1 _) hz.2.2
  have hy' : y + unit _ μ = img h (base j) j z' := img_unit (base j) hz.1 μ
  have hRaw : averaged S (moveC U₀ A) j μ y =
      expU (Complex.I • X) * (expU (Complex.I • B j μ y) * V j μ y) *
        (expU (Complex.I • Z))⁻¹ := by
    rw [averaged_eq_gauge_factorData S .mean U₀ (moveC U₀ A) j (hj.trans hn)]
    change F.2 y * F.1 μ y * (F.2 (y + unit _ μ))⁻¹ = _
    rw [hy', hXe, hZe, (hChart.1 j hj μ z hz).2]
    rfl
  have hb := hChart.2.2.1 j hj μ z hz
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  obtain ⟨hEq, hNorm⟩ := rawBase_exp G (VBchain_mem _ _ _ G hGc U₀ hU₀ j μ y)
    hs (hXn.trans (by dsimp only [s]; nlinarith [mul_nonneg ht he]))
    (hb.trans (by dsimp only [s]; nlinarith [mul_nonneg (mul_nonneg hC₂ ht) he]))
    (hZn.trans (by dsimp only [s]; nlinarith [mul_nonneg ht he])) hSize hRaw
  refine ⟨hEq, hNorm.trans ?_⟩
  dsimp only [s]
  nlinarith [mul_nonneg ht he, mul_nonneg (mul_nonneg hC₂ ht) he]

/-- The canonical normalized levels, the relative form and the site
factors over the complex base all have the physical order estimates. -/
def AdmissiblePairOrderLevels (G : GaugeGroup N) (S : SeqDom) (U₀ : Cfg[S])
    (A H : Forms[S]) (n : ℕ) (d : Fin 4) (c : Fin 4 → ℤ) (α t' t C₂ : ℝ) : Prop :=
  let h := hS S
  let base := baseOf h S.mT S.k c n
  let V := VBchain h S.mT S.k G U₀
  let U := moveC U₀ A
  let W := moveC U H
  let V' := averaged S U
  let B := BchainV h S.mT S.k V' H
  AdmissibleChartLevels G S U₀ A n d c α t' ∧
  (∀ l ≤ n, ∀ x, Lat (Lz h) l x → Rg h n d l x →
    ∃ Z : Mat, (admissibleFactorData S .mean U₀ U l).2 (img h (base l) l x) =
      expU (Complex.I • Z) ∧ ‖Z‖ ≤ C₂ * t' * (Lreal[h] ^ (n - l))⁻¹) ∧
  (∀ l ≤ n, ∀ μ x, RB h n d l x μ →
    let y := img h (base l) l x
    V' l μ y = moveC (V l) (rawBaseLevelForm S G U₀ A l) μ y ∧
    ‖rawBaseLevelForm S G U₀ A l μ y‖ ≤ 4 * (2 * C₂ + 5) * t' * (Lreal[h] ^ (n - l))⁻¹ ∧
    (admissibleFactorData S .mean U W l).1 μ y = moveC (V' l) (B l) μ y ∧
    ‖B l μ y‖ ≤ 2 * t * (Lreal[h] ^ (n - l))⁻¹) ∧
  (∀ l ≤ n, ∀ x, Lat (Lz h) l x → Rg h n d l x →
    ∃ Z : Mat, (admissibleFactorData S .mean U W l).2 (img h (base l) l x) =
      expU (Complex.I • Z) ∧ ‖Z‖ ≤ C₂ * t * (Lreal[h] ^ (n - l))⁻¹)

theorem admissiblePairOrderLevels_mono (G : GaugeGroup N) (S : SeqDom) (U₀ : Cfg[S])
    (A H : Forms[S]) (n : ℕ) (d : Fin 4) (c : Fin 4 → ℤ) {α t' t C₂ C₂' : ℝ}
    (ht' : 0 ≤ t') (ht : 0 ≤ t) (hC₂ : C₂ ≤ C₂')
    (h : AdmissiblePairOrderLevels G S U₀ A H n d c α t' t C₂) :
    AdmissiblePairOrderLevels G S U₀ A H n d c α t' t C₂' := by
  refine ⟨h.1, ?_, ?_, ?_⟩
  · intro l hl x hx hR
    obtain ⟨Z, hZ, hZn⟩ := h.2.1 l hl x hx hR
    exact ⟨Z, hZ, hZn.trans (by gcongr)⟩
  · intro l hl μ x hx y
    obtain ⟨hD, hDn, hF, hB⟩ := h.2.2.1 l hl μ x hx
    exact ⟨hD, hDn.trans (by gcongr), hF, hB⟩
  · intro l hl x hx hR
    obtain ⟨Z, hZ, hZn⟩ := h.2.2.2 l hl x hx hR
    exact ⟨Z, hZ, hZn.trans (by gcongr)⟩
-- Feed the raw complex base and its relative moves into the existing order theorem.
/-- Quantitative levels of the actual move over a small complex base. -/
theorem admissiblePair_order_levels (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ C₂ : ℝ, 0 < δ ∧ 0 ≤ C₂ ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (U₀ : Cfg[S]), IsGField G U₀ → ∀ (n : ℕ), n ≤ S.k →
      ∀ (d : Fin 4) (c : Fin 4 → ℤ) (α t' t : ℝ),
      (∀ l < n, 4 * hS S + 4 ≤ LevelN[S,l]) →
      0 ≤ α → α ≤ δ → 0 ≤ t' → t' ≤ δ → 0 ≤ t → t ≤ δ →
      let b := baseOf (hS S) S.mT S.k c n
      (∀ μ ν x, Lat (Lz (hS S)) 0 x → Rg (hS S) n d 0 x →
        Rg (hS S) n d 0 (x + Pi.single μ 1) → Rg (hS S) n d 0 (x + Pi.single ν 1) →
        Rg (hS S) n d 0 (x + Pi.single μ 1 + Pi.single ν 1) →
        hs ((plaq U₀ μ ν (img (hS S) (b 0) 0 x) : Mat) - 1) ≤
          α * ((Lreal[hS S] ^ 2)⁻¹) ^ n) →
      ∀ (A H : Forms[S]),
        (∀ ρ x, RB (hS S) n d 0 x ρ → ‖A ρ (img (hS S) (b 0) 0 x)‖ ≤ t' * (Lreal[hS S] ^ n)⁻¹) →
        (∀ ρ x, RB (hS S) n d 0 x ρ → ‖H ρ (img (hS S) (b 0) 0 x)‖ ≤ t * (Lreal[hS S] ^ n)⁻¹) →
        AdmissiblePairOrderLevels G S U₀ A H n d c α t' t C₂ := by
  obtain ⟨δA, Cbase, hδA, hCbase, hAChart⟩ := admissibleFactorData_quantitative_chart G hGc h hh
  obtain ⟨δH, D, Cmove, hδH, hD, hCmove, hOrder⟩ := order_H_active (N := N) h hh
  let C₂ := max Cbase Cmove
  let C := 4 * (2 * Cbase + 5)
  let K := 1 + (2 + C) + 2 + D * (4 + C) + Cmove + 1536 * (Cbase + 2)
  let η := min (δH / 2) (1 / 256 : ℝ)
  let δ := min δA (η / K)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hK₀ : 0 ≤ D * (4 + C) := by positivity
  have hK₁ : 0 ≤ 1536 * (Cbase + 2) := by positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hBudget {s E : ℝ} (hs : 0 ≤ s) (hs' : s ≤ δ) (hE : E ≤ K) : E * s ≤ η := calc
    _ ≤ K * s := mul_le_mul_of_nonneg_right hE hs
    _ ≤ K * (η / K) := mul_le_mul_of_nonneg_left (hs'.trans (min_le_right _ _)) hK.le
    _ = η := by field_simp
  refine ⟨δ, C₂, lt_min hδA (by positivity), hCbase.trans (le_max_left _ _), ?_⟩
  intro S hEq U₀ hU₀ n hn d c α t' t hSize hα hαδ ht' ht'δ ht htδ base hP A H hA hH
  subst h
  let L := Lreal[hS S]
  let V := VBchain (hS S) S.mT S.k G U₀
  let U := moveC U₀ A
  let W := moveC U H
  let V' := averaged S U
  let W' := averaged S W
  let B := BchainV (hS S) S.mT S.k V' H
  let g := gchainV (hS S) S.mT S.k V' H
  let a₀ := fun l => 2 * (α * ((L ^ 2)⁻¹) ^ (n - l))
  let a₁ := fun l => C * t' * (L ^ (n - l))⁻¹
  let e := 2 * α + C * t'
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast (by omega : 1 ≤ 2 * hS S + 1)
  have hV := VBchain_mem (hS S) S.mT S.k G hGc U₀ hU₀
  obtain ⟨hChart, hv⟩ := hAChart S rfl U₀ hU₀ n hn d c α t' hSize hα (hαδ.trans (min_le_left _ _))
    ht' (ht'δ.trans (min_le_left _ _)) hP A hA
  have hv' := fun l hl x hx hx' => (hv l hl x hx hx').1
  have hSmall' : 1536 * ((Cbase + 2) * t') ≤ 1 := by
    have he := hBudget ht' ht'δ (show 1536 * (Cbase + 2) ≤ K by dsimp only [K]; linarith)
    have hη' : η ≤ 1 / 256 := min_le_right _ _
    nlinarith only [he, hη']
  have hRaw := rawBaseLevelForm_of_chart G hGc S U₀ A n hn d c hU₀ ht' hCbase hSmall' hChart hv'
  have hUp (l : ℕ) (hl : l < n) (x : Fin 4 → ℤ) (hx : Lat (Lz (hS S)) (l + 1) x) :
      up (hS S) S.mT S.k l (img (hS S) (base (l + 1)) (l + 1) x) =
        img (hS S) (base l) l x :=
    up_img _ _ _ base l (hl.trans_le hn) (base_up _ _ _ c n l hl (hl.trans_le hn)) x hx
  have hBoxes (l : ℕ) (hl : l < n) (μ : Fin 4) (x : Fin 4 → ℤ) (hx : RB (hS S) n d (l + 1) x μ) :
      (∀ ρ σ z, PlaqIn (boxR (img (hS S) (base l) l x) (loD (hS S)) (hiD (hS S) μ μ)) ρ σ z →
        hs ((plaq (V l) ρ σ z : Mat) - 1) ≤ a₀ l) ∧
      (∀ ρ z, BoxBond (img (hS S) (base l) l x) (hS S) μ ρ z →
        ‖rawBaseLevelForm S G U₀ A l ρ z‖ ≤ a₁ l) := by
    refine ⟨hChart.2.1 l hl μ x hx, ?_⟩
    intro ρ z hz
    obtain ⟨z', hz', h₀, h₁, rfl⟩ := box_site (hSize l hl) (base l) hx.1 hx.2.1 hx.2.2 hz
    exact (hRaw l hl.le ρ z' ⟨hz', h₀, h₁⟩).2
  have hBud (l : ℕ) (_ : l < n) :
      0 ≤ a₀ l ∧ 0 ≤ a₁ l ∧ a₀ l + a₁ l ≤ e * (L ^ (n - l))⁻¹ := by
    have hi : (L ^ (n - l))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
    have hpow : ((L ^ 2)⁻¹) ^ (n - l) = ((L ^ (n - l))⁻¹) ^ 2 := by
      rw [← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 (n - l)]
    have hz : 0 ≤ (L ^ (n - l))⁻¹ := by positivity
    have hz' := mul_le_mul_of_nonneg_right hi hz
    refine ⟨by dsimp only [a₀]; positivity, by dsimp only [a₁]; positivity, ?_⟩
    dsimp only [a₀, a₁, e]
    rw [hpow]
    nlinarith [mul_le_mul_of_nonneg_left hz' hα]
  let s := max α (max t' t)
  have hs : 0 ≤ s := hα.trans (le_max_left _ _)
  have hsδ : s ≤ δ := max_le hαδ (max_le ht'δ htδ)
  have he : e ≤ (2 + C) * s := by
    dsimp only [e]
    nlinarith [mul_le_mul_of_nonneg_left (show t' ≤ s from
      (le_max_left _ _).trans (le_max_right α _)) hC, show α ≤ s from le_max_left _ _]
  have htS : t ≤ s := (le_max_right _ _).trans (le_max_right α _)
  have heD : e ≤ δH := (he.trans (hBudget hs hsδ (by dsimp only [K]; linarith))).trans
    ((min_le_left _ _).trans (by linarith))
  have htD : 2 * t < δH := by
    have he' := hBudget ht htδ (show (2 : ℝ) ≤ K by dsimp only [K]; linarith)
    exact he'.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hDE : D * (e + 2 * t) ≤ 1 := by
    have hES : e + 2 * t ≤ (4 + C) * s := by linarith
    have hDS := mul_le_mul_of_nonneg_left hES hD
    have hKS := hBudget hs hsδ (show D * (4 + C) ≤ K by dsimp only [K]; linarith)
    have hη' : η ≤ 1 / 256 := min_le_right _ _
    nlinarith only [hDS, hKS, hη']
  have hCmt : Cmove * t ≤ 1 / 256 := (hBudget ht htδ (by dsimp only [K]; linarith)).trans
    (min_le_right _ _)
  have hInput := hOrder n d (fun l => LevelN[S,l]) hSize base V V' W'
    (rawBaseLevelForm S G U₀ A) B g a₀ a₁ t e
    (fun l => (hV l).gauge)
    (fun l hl ρ x hx h₀ h₁ => (hRaw l hl.le ρ x ⟨hx, h₀, h₁⟩).1)
    (fun l hl ρ x hx h₀ h₁ => hBoxes l hl ρ x ⟨hx, h₀, h₁⟩)
    (fun l hl ρ x hx _ _ => mpow_level _ _ _ U c n l hl (hl.trans_le hn) ρ x hx)
    (fun l hl ρ x hx _ _ => mpow_level _ _ _ W c n l hl (hl.trans_le hn) ρ x hx)
    (fun _ _ _ _ _ => rfl)
    (fun l hl ρ x hx _ _ => by simp only [B, BchainV, hUp l hl x hx])
    (fun l hl x hx _ => by simp only [g, gchainV, hUp l hl x hx, B])
    (fun _ => rfl)
    hBud ht (by dsimp only [e]; positivity) heD htD hDE hCmt
    (fun ρ x hx h₀ h₁ => hH ρ x ⟨hx, h₀, h₁⟩)
  have hFactor (l : ℕ) (hl : l ≤ n) (x : Fin 4 → ℤ)
      (hx : Lat (Lz (hS S)) l x) (hR : Rg (hS S) n d l x) :
      (admissibleFactorData S .mean U W l).2 (img (hS S) (base l) l x) =
        g l (img (hS S) (base l) l x) :=
    admissibleFactorData_eq_gchainV S U W H V' n hn d c hSize
      (fun j hj ρ x hx => ⟨rfl, ((hInput j hj).1 ρ x hx.1 hx.2.1 hx.2.2).1⟩)
      l hl x hx hR
  refine ⟨hChart, ?_, ?_, ?_⟩
  · intro l hl x hx hR
    obtain ⟨Z, hZ, hZn⟩ := hv' l hl x hx hR
    exact ⟨Z, hZ, hZn.trans (by dsimp only [C₂]; gcongr; exact le_max_left _ _)⟩
  · intro l hl μ x hx y
    have hb := (hInput l hl).1 μ x hx.1 hx.2.1 hx.2.2
    have hr := hRaw l hl μ x hx
    refine ⟨hr.1, hr.2.trans ?_, ?_, hb.2⟩
    · dsimp only [C₂]; gcongr; exact le_max_left _ _
    · let x' := x + Lz (hS S) ^ l • Pi.single μ 1
      have he' : y + unit _ μ = img (hS S) (base l) l x' := img_unit (base l) hx.1 μ
      let F := admissibleFactorData S .mean U W l
      have hb' : F.1.gauge F.2 μ y = (moveC (V' l) (B l)).gauge (g l) μ y := by
        rw [← averaged_eq_gauge_factorData S .mean U W l (hl.trans hn)]
        exact hb.1
      simp only [Config.gauge] at hb'
      rw [he', hFactor l hl x hx.1 hx.2.1,
        hFactor l hl x' (lat_add_smul hx.1 _) hx.2.2] at hb'
      exact mul_left_cancel (mul_right_cancel hb')
  · intro l hl x hx hR
    rw [hFactor l hl x hx hR]
    obtain ⟨Z, hZ, hZn⟩ := (hInput l hl).2 x hx hR
    exact ⟨Z, hZ, hZn.trans (by dsimp only [C₂]; gcongr; exact le_max_right _ _)⟩

end

end CoreLean.RetainedAdmissiblePair
