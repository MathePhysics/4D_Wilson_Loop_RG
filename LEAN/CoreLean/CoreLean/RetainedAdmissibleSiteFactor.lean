module

public import CoreLean.RetainedAdmissibleIdentity
public import CoreLean.WalkTransports
public import CoreLean.WalkTransportsC
public import CoreLean.RelativeAverageKernelsLocality

@[expose] public section

/-! The relative-average charts for the canonical admissible site factors. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage
open AxialStraightLattice BoxGeometry AxialReference LatticePaths LatticeKappa
open BlockPaths LevelsBridge SFBounds RegularAverages PairConcrete WalkLocal
open Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section
variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "LevelN[" S "]" => nn (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

/-- The canonical factors and the relative-average recursion agree in a
two-block chart. The raw average, its reference, and the gauge decomposition
are compared only on the bonds of the chart. -/
theorem admissibleFactorData_eq_gchainV (S : SeqDom) (U₀ W : Cfg[S]) (A : Forms[S])
    (V : ∀ l, Config N (LevelN[S] l)) (n : ℕ) (hn : n ≤ S.k) (d : Fin 4) (c : Fin 4 → ℤ)
    (hSize : ∀ l < n, 4 * hS S + 4 ≤ LevelN[S] l)
    (hData : let base := baseOf (hS S) S.mT S.k c n
     let y := fun l x => img (hS S) (base l) l x
     let B := BchainV (hS S) S.mT S.k V A
     let g := gchainV (hS S) S.mT S.k V A
     ∀ l ≤ n, ∀ ρ x, RB (hS S) n d l x ρ →
      averaged S U₀ l ρ (y l x) = V l ρ (y l x) ∧
        averaged S W l ρ (y l x) = ((AverageHolo.moveC (V l) (B l)).gauge (g l)) ρ (y l x)) :
    let base := baseOf (hS S) S.mT S.k c n
    ∀ l ≤ n, ∀ x, Lat (Lz (hS S)) l x → Rg (hS S) n d l x →
      (admissibleFactorData S .mean U₀ W l).2 (img (hS S) (base l) l x) =
        gchainV (hS S) S.mT S.k V A l (img (hS S) (base l) l x) := by
  let h := hS S
  let base := baseOf h S.mT S.k c n
  let B := BchainV h S.mT S.k V A
  let g := gchainV h S.mT S.k V A
  let F := admissibleFactorData S .mean U₀ W
  change ∀ l ≤ n, ∀ x, Lat (Lz h) l x → Rg h n d l x → (F l).2
    (img h (base l) l x) = g l (img h (base l) l x)
  intro l
  induction l with
  | zero => intros; rfl
  | succ l ih =>
    intro hl x hx hR
    have hlt : l < n := Nat.lt_of_succ_le hl
    have hlk := hlt.trans_le hn
    have hSmall : 4 * h + 2 ≤ LevelN[S] l := by have := hSize l hlt; omega
    let z := img h (base l) l x
    have hUp : up h S.mT S.k l (img h (base (l + 1)) (l + 1) x) = z :=
      up_img h S.mT S.k base l hlk (base_up h S.mT S.k c n l hlt hlk) x hx
    have hAgree : ∀ ρ x', RB h n d l x' ρ →
        (F l).1 ρ (img h (base l) l x') = AverageHolo.moveC (V l) (B l) ρ (img h (base l) l x') := by
      intro ρ x' hB
      let p := img h (base l) l x'
      let q := x' + Lz h ^ l • Pi.single ρ 1
      have hEq : ((F l).1.gauge (F l).2) ρ p =
          ((AverageHolo.moveC (V l) (B l)).gauge (g l)) ρ p := by
        rw [← averaged_eq_gauge_factorData S .mean U₀ W l hlk.le]
        exact (hData l hlt.le ρ x' hB).2
      have hp := ih hlt.le x' hB.1 hB.2.1
      have hq := ih hlt.le q (lat_add_smul hB.1 _) hB.2.2
      have hpq : p + unit (LevelN[S] l) ρ = img h (base l) l q := img_unit (base l) hB.1 ρ
      simp only [Config.gauge] at hEq
      rw [hpq, show (F l).2 p = g l p from hp, hq] at hEq
      change (F l).1 ρ p = AverageHolo.moveC (V l) (B l) ρ p
      calc
        _ = (g l p)⁻¹ * ((g l p) * (F l).1 ρ p * (g l (img h (base l) l q))⁻¹) *
              g l (img h (base l) l q) := by group
        _ = _ := by rw [hEq]; group
    have hSupports : ∀ ρ p, Bm z h p → Bm z h (p + unit (LevelN[S] l) ρ) →
        averaged S U₀ l ρ p = V l ρ p ∧ (F l).1 ρ p = AverageHolo.moveC (V l) (B l) ρ p := by
      intro ρ p hp hq
      obtain ⟨x', b, hx', h0, h1, he⟩ := rg_end_img (base l) hl hx hR
      change Bm (img h (base l) l x) h p at hp
      change Bm (img h (base l) l x) h (p + unit (LevelN[S] l) ρ) at hq
      rw [he] at hp hq
      obtain ⟨w, hw, hw₀, hw₁, rfl⟩ := box_site (hSize l hlt) (base l) hx' h0 h1
        (boxBond_of_end hSmall b hp hq)
      exact ⟨(hData l hlt.le ρ w ⟨hw, hw₀, hw₁⟩).1, hAgree ρ w ⟨hw, hw₀, hw₁⟩⟩
    have hT₀ := trans_local hSmall (fun ρ p hp hq => (hSupports ρ p hp hq).1)
    have hT := trans_local hSmall (fun ρ p hp hq => (hSupports ρ p hp hq).2)
    have hStep : admissibleStepFactor S .mean U₀ l (F l).1
        (img h (base (l + 1)) (l + 1) x) = siteFactor (V l) (B l) z h := by
      unfold admissibleStepFactor
      rw [hUp]
      have hL : (S.L : ℂ) = ((2 * hS S + 1 : ℕ) : ℂ) := by exact_mod_cast L_eq S
      simp only [h] at hT₀ hT ⊢
      simp only [blockTransport, expMeanLog, siteFactor, hL, hT₀, hT]
    change (F l).2 (up h S.mT S.k l (img h (base (l + 1)) (l + 1) x)) *
        admissibleStepFactor S .mean U₀ l (F l).1 (img h (base (l + 1)) (l + 1) x) =
      g l (up h S.mT S.k l (img h (base (l + 1)) (l + 1) x)) *
        siteFactor (V l) (B l) (up h S.mT S.k l (img h (base (l + 1)) (l + 1) x)) h
    rw [hStep, hUp, ih hlt.le x (CoreLean.AxialStraightLattice.lat_le hx) (rg_mono hR)]

section GaugeChart

variable [NeZero N]
local notation "Lreal[" h "]" => (((2 * h + 1 : ℕ) : ℝ))

private def bondEval (S : SeqDom) (ρ : Fin 4) (z : Site (SequenceAverages.N0 S)) :
    Forms[S] →L[ℂ] Mat :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) z).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat) ρ)

/-- Comparison of the canonical reference averages with their group-valued
recursion on a two-block chart with small fine plaquettes. -/
theorem vbchain_chart_reference (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m k n : ℕ), n ≤ k →
      ∀ (U₀ : Config N (nn h m k 0)), IsGField G U₀ →
      ∀ (d : Fin 4) (c : Fin 4 → ℤ) (α : ℝ),
      (∀ l < n, 4 * h + 4 ≤ nn h m k l) → 0 ≤ α → α ≤ δ →
      let base := baseOf h m k c n
      (∀ μ ν x, Lat (Lz h) 0 x → Rg h n d 0 x → Rg h n d 0 (x + Pi.single μ 1) →
        Rg h n d 0 (x + Pi.single ν 1) → Rg h n d 0 (x + Pi.single μ 1 + Pi.single ν 1) →
        hs ((plaq U₀ μ ν (img h (base 0) 0 x) : Mat) - 1) ≤ α * ((Lreal[h] ^ 2)⁻¹) ^ n) →
      let V := VBchain h m k G U₀
      (∀ l ≤ n, ∀ ρ x, RB h n d l x ρ →
        Mpow h m k (fun _ => True) (fun W : GLN => LogM (W : Mat)) U₀ l ρ
          (img h (base l) l x) = V l ρ (img h (base l) l x)) ∧
      ∀ l < n, ∀ ρ x, RB h n d (l + 1) x ρ →
        V (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = avgM (V l) (img h (base l) l x) ρ h ∧
        ∀ μ ν z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ ν z →
          hs ((plaq (V l) μ ν z : Mat) - 1) ≤ 2 * (α * ((Lreal[h] ^ 2)⁻¹) ^ (n - l)) := by
  classical
  obtain ⟨δP, hδP, hPL⟩ := plaq_levels_active G hGc (NeZero.pos N)
  choose δA hδA hA using fun ρ : Fin 4 => avgM_eq_avgB G hGc h ρ
  let δAmin := Finset.univ.inf' Finset.univ_nonempty δA
  have hδAmin : 0 < δAmin := (Finset.lt_inf'_iff _).2 fun ρ _ => hδA ρ
  refine ⟨min δP (δAmin / 2), lt_min hδP (by positivity), ?_⟩
  intro m k n hn U₀ hU d c α hSize hα hαδ base hP V
  let K : ℝ := (Lreal[h] ^ 2)⁻¹
  let a := fun l => 2 * (α * K ^ (n - l))
  have hK : K ≤ 1 := by
    dsimp [K]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)))
  have hUp (l : ℕ) (hl : l < n) (x : Fin 4 → ℤ) (hx : Lat (Lz h) (l + 1) x) :
      up h m k l (img h (base (l + 1)) (l + 1) x) = img h (base l) l x :=
    up_img h m k base l (hl.trans_le hn) (base_up h m k c n l hl (hl.trans_le hn)) x hx
  have hVB := VBchain_mem h m k G hGc U₀ hU
  have hRef (l : ℕ) (hl : l < n) (ρ : Fin 4) (x : Fin 4 → ℤ) (hx : Lat (Lz h) (l + 1) x) :
      V (l + 1) ρ (img h (base (l + 1)) (l + 1) x) =
        avgB G (V l) (img h (base l) l x) ρ (2 * h + 1) (offP h) (ordG h) := by
    simp only [V, VBchain, hUp l hl x hx]
  have hPlaq := hPL h hh n d (nn h m k) hSize base V (fun l _ => hVB l)
    (offP h) (ordG h) (by simp [Pts]) (fun p => card_ords_pos (offP h p))
    (offP_inM h) (ordG_perm h) α hα (hαδ.trans (min_le_left _ _)) hP
  have hBox (l : ℕ) (hl : l < n) (ρ : Fin 4) (x : Fin 4 → ℤ) (hx : RB h n d (l + 1) x ρ) :
      ∀ μ ν z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ ν z →
        hs ((plaq (V l) μ ν z : Mat) - 1) ≤ a l := by
    intro μ ν z hz
    by_cases he : μ = ν
    · subst ν
      rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      dsimp [a, K]
      positivity
    · obtain ⟨x', hx', r₀, r₁, r₂, rfl⟩ :=
        box_plaq (hSize l hl) (base l) hx.1 hx.2.1 hx.2.2 hz
      exact hPlaq l hl.le (fun m hm i z hLat _ _ => hRef m (hm.trans hl) i z hLat)
        μ ν he x' hx' r₀ r₁ r₂
  have hRec (l : ℕ) (hl : l < n) (ρ : Fin 4) (x : Fin 4 → ℤ) (hx : RB h n d (l + 1) x ρ) :
      V (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = avgM (V l) (img h (base l) l x) ρ h := by
    have hA0 : 0 ≤ a l := by dsimp [a, K]; positivity
    have hAl : a l ≤ 2 * α := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right hα (pow_le_one₀ (by dsimp [K]; positivity) hK)) (by norm_num)
    have hAlpha : 2 * α ≤ δA ρ := by
      have hα' := hαδ.trans (min_le_right _ _)
      have hρ : δAmin ≤ δA ρ := Finset.inf'_le _ (Finset.mem_univ ρ)
      linarith only [hα', hρ]
    exact (hRef l hl ρ x hx.1).trans ((hA ρ _ (hVB l) (hSize l hl) _ _
      hA0 (hAl.trans hAlpha) (hBox l hl ρ x hx)).symm)
  refine ⟨?_, fun l hl ρ x hx => ⟨hRec l hl ρ x hx, hBox l hl ρ x hx⟩⟩
  intro l
  induction l with
  | zero => intros; rfl
  | succ l ih =>
    intro hl ρ x hx
    have hlt := Nat.lt_of_succ_le hl
    rw [mpow_level h m k U₀ c n l hlt (hlt.trans_le hn) ρ x hx.1, hRec l hlt ρ x hx]
    refine avgM_local (by have := hSize l hlt; omega) fun ν z hz₀ hz₁ => ?_
    obtain ⟨x', hx', q₀, q₁, rfl⟩ :=
      box_site (hSize l hlt) (base l) hx.1 hx.2.1 hx.2.2 ⟨hz₀, hz₁⟩
    exact ih hlt.le ν x' ⟨hx', q₀, q₁⟩

/-- Agreement of the canonical normalization with the local reference
and relative levels, including the bounds on those levels. -/
def AdmissibleChartLevels (G : GaugeGroup N) (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S])
    (n : ℕ) (d : Fin 4) (c : Fin 4 → ℤ) (α t : ℝ) : Prop :=
  let h := hS S
  let base := baseOf h S.mT S.k c n
  let V := VBchain h S.mT S.k G U₀
  let B := BchainV h S.mT S.k V A
  let g := gchainV h S.mT S.k V A
  let F := admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ A)
  (∀ l ≤ n, ∀ ρ x, RB h n d l x ρ →
    averaged S U₀ l ρ (img h (base l) l x) = V l ρ (img h (base l) l x) ∧
    (F l).1 ρ (img h (base l) l x) =
      AverageHolo.moveC (V l) (B l) ρ (img h (base l) l x)) ∧
  (∀ l < n, ∀ ρ x, RB h n d (l + 1) x ρ →
    ∀ μ ν z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ ν z →
      hs ((plaq (V l) μ ν z : Mat) - 1) ≤ 2 * (α * ((Lreal[h] ^ 2)⁻¹) ^ (n - l))) ∧
  (∀ l ≤ n, ∀ ρ x, RB h n d l x ρ →
    ‖B l ρ (img h (base l) l x)‖ ≤ 2 * t * (Lreal[h] ^ (n - l))⁻¹) ∧
  (∀ l ≤ n, ∀ x, Lat (Lz h) l x → Rg h n d l x →
    (F l).2 (img h (base l) l x) = g l (img h (base l) l x))
/-- Uniform chart estimates for the canonical accumulated factors. All
smallness hypotheses refer to the input on the two-block region at level zero. -/
theorem admissibleFactorData_quantitative_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ C₁ : ℝ, 0 < δ ∧ 0 ≤ C₁ ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (U₀ : Cfg[S]), IsGField G U₀ →
      ∀ (n : ℕ), n ≤ S.k → ∀ (d : Fin 4) (c : Fin 4 → ℤ) (α t : ℝ),
      (∀ l < n, 4 * hS S + 4 ≤ LevelN[S] l) → 0 ≤ α → α ≤ δ → 0 ≤ t → t ≤ δ →
      let base := baseOf (hS S) S.mT S.k c n
      (∀ μ ν x, Lat (Lz (hS S)) 0 x → Rg (hS S) n d 0 x →
        Rg (hS S) n d 0 (x + Pi.single μ 1) → Rg (hS S) n d 0 (x + Pi.single ν 1) →
        Rg (hS S) n d 0 (x + Pi.single μ 1 + Pi.single ν 1) →
        hs ((plaq U₀ μ ν (img (hS S) (base 0) 0 x) : Mat) - 1) ≤ α * ((Lreal[hS S] ^ 2)⁻¹) ^ n) →
      ∀ (A : Forms[S]), (∀ ρ x, RB (hS S) n d 0 x ρ →
        ‖A ρ (img (hS S) (base 0) 0 x)‖ ≤ t * (Lreal[hS S] ^ n)⁻¹) →
      AdmissibleChartLevels G S U₀ A n d c α t ∧
      ∀ l ≤ n, ∀ x, Lat (Lz (hS S)) l x → Rg (hS S) n d l x →
        (∃ Z : Mat, (admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ A) l).2
          (img (hS S) (base l) l x) = expU (Complex.I • Z) ∧
            ‖Z‖ ≤ C₁ * t * (Lreal[hS S] ^ (n - l))⁻¹) ∧
        ((∀ l, 4 * hS S + 4 ≤ LevelN[S] l) →
          (∀ ρ x, RB (hS S) n d 0 x ρ →
            ‖A ρ (img (hS S) (base 0) 0 x)‖ < t * (Lreal[hS S] ^ n)⁻¹) →
          DifferentiableAt ℂ (fun A' : Forms[S] =>
          ((admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ A') l).2
            (img (hS S) (base l) l x) : Mat)) A) := by
  obtain ⟨δR, hδR, hRefChart⟩ := vbchain_chart_reference G hGc h hh
  obtain ⟨δH, C, C₁, hδH, hC, hC₁, hH⟩ := order_H_active (N := N) h hh
  obtain ⟨δF, hδF, hF⟩ := forms_differentiableAt (N := N) h
  obtain ⟨δG, hδG, hG⟩ := gauge_differentiableAt (N := N) h
  let δ := min δR (min (δH / 4) (min (δF / 4) (min (δG / 4)
    (min (1 / (4 * (C + 1))) (1 / (256 * (C₁ + 1)))))))
  have δR' : δ ≤ δR := min_le_left _ _
  have δH' : δ ≤ δH / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have δF' : δ ≤ δF / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have δG' : δ ≤ δG / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have δC' : δ ≤ 1 / (4 * (C + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have δC₁' : δ ≤ 1 / (256 * (C₁ + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  refine ⟨δ, C₁, ?_, hC₁, ?_⟩
  · dsimp only [δ]
    exact lt_min hδR (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  intro S hEq U₀ hU n hn d c α t hSize hα hαδ ht htδ base hP A hAweak
  subst h
  let h := hS S
  let m := S.mT
  let k := S.k
  let V := VBchain h m k G U₀
  let W (A' : Forms[S]) := averaged S (AverageHolo.moveC U₀ A')
  let B (A' : Forms[S]) := BchainV h m k V A'
  let g (A' : Forms[S]) := gchainV h m k V A'
  let a₀ (j : ℕ) := 2 * (α * ((Lreal[h] ^ 2)⁻¹) ^ (n - j))
  let s₀ (j : ℕ) := 2 * t * (Lreal[h] ^ (n - j))⁻¹
  let R := t * (Lreal[h] ^ n)⁻¹
  obtain ⟨hCanonical, hRec⟩ := hRefChart m k n hn U₀ hU d c α
    hSize hα (hαδ.trans δR') hP
  have hVB := VBchain_mem h m k G hGc U₀ hU
  have hUp (j : ℕ) (hj : j < n) (w : Fin 4 → ℤ) (hw : Lat (Lz h) (j + 1) w) :
      up h m k j (img h (base (j + 1)) (j + 1) w) = img h (base j) j w :=
    up_img h m k base j (hj.trans_le hn) (base_up h m k c n j hj (hj.trans_le hn)) w hw
  have hLevels (A' : Forms[S]) (j : ℕ) (hj : j < n) (ρ : Fin 4) (w : Fin 4 → ℤ)
      (hw : Lat (Lz h) (j + 1) w) :
      W A' (j + 1) ρ (img h (base (j + 1)) (j + 1) w) =
        avgM (W A' j) (img h (base j) j w) ρ h ∧
      B A' (j + 1) ρ (img h (base (j + 1)) (j + 1) w) =
        relLog (V j) (B A' j) (img h (base j) j w) ρ h := by
    refine ⟨mpow_level h m k _ c n j hj (hj.trans_le hn) ρ w hw, ?_⟩
    simp only [B, BchainV, hUp j hj w hw]
  have hGauge (A' : Forms[S]) (j : ℕ) (hj : j < n) (w : Fin 4 → ℤ)
      (hw : Lat (Lz h) (j + 1) w) :
      g A' (j + 1) (img h (base (j + 1)) (j + 1) w) =
        g A' j (img h (base j) j w) * siteFactor (V j) (B A' j) (img h (base j) j w) h := by
    simp only [g, gchainV, hUp j hj w hw, B]
  have hBoxes (j : ℕ) (hj : j < n) (ρ : Fin 4) (w : Fin 4 → ℤ) (hw : RB h n d (j + 1) w ρ) :
      (∀ μ ν z, PlaqIn (boxR (img h (base j) j w) (loD h) (hiD h ρ ρ)) μ ν z →
        hs ((plaq (V j) μ ν z : Mat) - 1) ≤ a₀ j) ∧
      (∀ ν z, BoxBond (img h (base j) j w) h ρ ν z → ‖(0 : Form1 N (LevelN[S] j)) ν z‖ ≤ 0) :=
    ⟨(hRec j hj ρ w hw).2, fun _ _ _ => by simp⟩
  have hL : 1 ≤ Lreal[h] := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hLpos : 0 < Lreal[h] := lt_of_lt_of_le zero_lt_one hL
  have hKpow (j : ℕ) : ((Lreal[h] ^ 2)⁻¹) ^ j ≤ (Lreal[h] ^ j)⁻¹ := by
    rw [show ((Lreal[h] ^ 2)⁻¹) ^ j = ((Lreal[h] ^ j) ^ 2)⁻¹ by
      simp [inv_pow, ← pow_mul, Nat.mul_comm]]
    exact inv_anti₀ (pow_pos hLpos j)
      (le_self_pow₀ (one_le_pow₀ hL) (by decide : (2 : ℕ) ≠ 0))
  have hDecay (j : ℕ) : a₀ j ≤ 2 * α * (Lreal[h] ^ (n - j))⁻¹ := by
    simpa only [a₀, mul_assoc] using mul_le_mul_of_nonneg_left (hKpow (n - j))
      (show 0 ≤ 2 * α by positivity)
  have hA₀ (j : ℕ) : 0 ≤ a₀ j := by dsimp [a₀]; positivity
  have hS₀ (j : ℕ) : 0 ≤ s₀ j := by dsimp [s₀]; positivity
  have hA₁ (j : ℕ) : a₀ j ≤ 2 * α :=
    (hDecay j).trans (mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hL)))
  have hS₁ (j : ℕ) : s₀ j ≤ 2 * t :=
    mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL))
  have hInput (A' : Forms[S]) (hA' : ∀ ρ w, RB h n d 0 w ρ → ‖A' ρ (img h (base 0) 0 w)‖ ≤ R) :=
    hH n d (LevelN[S]) hSize base V V (W A') (fun _ => 0) (B A') (g A')
      a₀ (fun _ => 0) t (2 * α) (fun j => (hVB j).gauge)
      (fun _ _ _ _ _ _ _ => by rw [RelativeAverage.moveC_zero])
      (fun j hj ρ w hw r₀ r₁ => hBoxes j hj ρ w ⟨hw, r₀, r₁⟩)
      (fun j hj ρ w hw r₀ r₁ => (hRec j hj ρ w ⟨hw, r₀, r₁⟩).1)
      (fun j hj ρ w hw _ _ => (hLevels A' j hj ρ w hw).1)
      (fun _ _ _ _ _ => rfl)
      (fun j hj ρ w hw _ _ => (hLevels A' j hj ρ w hw).2)
      (fun j hj w hw _ => hGauge A' j hj w hw)
      (fun _ => rfl)
      (fun j _ => ⟨hA₀ j, le_rfl, by simpa only [add_zero] using hDecay j⟩)
      ht (by positivity)
      (by have := hαδ.trans δH'; linarith)
      (by have := htδ.trans δH'; linarith)
      (by
        have ha := (le_div_iff₀ (show 0 < 4 * (C + 1) by positivity)).1 δC'
        have hb := mul_le_mul_of_nonneg_left (show 2 * α + 2 * t ≤ 4 * δ by linarith) hC
        nlinarith)
      (by
        have ha := (le_div_iff₀ (show 0 < 256 * (C₁ + 1) by positivity)).1 δC₁'
        have hb := mul_le_mul_of_nonneg_left htδ hC₁
        nlinarith)
      (fun ρ w hw r₀ r₁ => hA' ρ w ⟨hw, r₀, r₁⟩)
  have hFactor (A' : Forms[S])
      (hA' : ∀ ρ w, RB h n d 0 w ρ → ‖A' ρ (img h (base 0) 0 w)‖ ≤ R)
      (l : ℕ) (hl : l ≤ n) (x : Fin 4 → ℤ) (hx : Lat (Lz h) l x) (hR : Rg h n d l x) :
      (admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ A') l).2 (img h (base l) l x) =
        g A' l (img h (base l) l x) :=
    admissibleFactorData_eq_gchainV S U₀ (AverageHolo.moveC U₀ A') A' V n hn d c hSize
      (fun j hj ρ w hw => ⟨hCanonical j hj ρ w hw,
        (hInput A' hA' j hj).1 ρ w hw.1 hw.2.1 hw.2.2 |>.1⟩)
      l hl x hx hR
  refine ⟨⟨?_, fun j hj ρ w hw => (hRec j hj ρ w hw).2,
    fun j hj ρ w hw => (hInput A hAweak j hj).1 ρ w hw.1 hw.2.1 hw.2.2 |>.2,
    hFactor A hAweak⟩, ?_⟩
  · intro j hj ρ w hw
    refine ⟨hCanonical j hj ρ w hw, ?_⟩
    let F := admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ A) j
    let z := img h (base j) j w
    let w' := w + Lz h ^ j • Pi.single ρ 1
    have hNorm : (F.1.gauge F.2) ρ z = ((AverageHolo.moveC (V j) (B A j)).gauge (g A j)) ρ z := by
      change ((admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ A) j).1.gauge
        (admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ A) j).2) ρ z = _
      rw [← averaged_eq_gauge_factorData S .mean U₀ (AverageHolo.moveC U₀ A) j (hj.trans hn)]
      exact (hInput A hAweak j hj).1 ρ w hw.1 hw.2.1 hw.2.2 |>.1
    have hz : F.2 z = g A j z := hFactor A hAweak j hj w hw.1 hw.2.1
    have hEnd : F.2 (z + unit _ ρ) = g A j (z + unit _ ρ) := by
      change F.2 (img h (base j) j w + unit _ ρ) = _
      rw [img_unit (base j) hw.1]
      exact hFactor A hAweak j hj w' (lat_add_smul hw.1 _) hw.2.2
    simp only [Config.gauge, hz, hEnd] at hNorm
    let e := z + unit (LevelN[S] j) ρ
    change g A j z * F.1 ρ z * (g A j e)⁻¹ =
      g A j z * AverageHolo.moveC (V j) (B A j) ρ z * (g A j e)⁻¹ at hNorm
    change F.1 ρ z = AverageHolo.moveC (V j) (B A j) ρ z
    calc
      _ = (g A j z)⁻¹ * (g A j z * F.1 ρ z * (g A j e)⁻¹) * g A j e := by group
      _ = _ := by rw [hNorm]; group
  intro l hl x hx hR
  refine ⟨?_, ?_⟩
  · rw [hFactor A hAweak l hl x hx hR]
    exact (hInput A hAweak l hl).2 x hx hR
  · intro hSizeGlobal hA
    have hData (j : ℕ) (hj : j < n) (ν : Fin 4) (w : Fin 4 → ℤ) (hw : RB h n d j w ν) :
        V j ν (img h (base j) j w) =
          AverageHolo.moveC (V j) (0 : Form1 N (LevelN[S] j)) ν (img h (base j) j w) ∧
        ‖B A j ν (img h (base j) j w)‖ ≤ s₀ j := by
      rw [RelativeAverage.moveC_zero]
      exact ⟨rfl, (hInput A hAweak j hj.le).1 ν w hw.1 hw.2.1 hw.2.2 |>.2⟩
    have hForms := hF n d (LevelN[S]) hSizeGlobal base V V (fun _ => 0) B A a₀ (fun _ => 0) s₀
      (fun j => (hVB j).gauge)
      (fun j hj ν w hw r₀ r₁ => hData j hj ν w ⟨hw, r₀, r₁⟩)
      (fun j hj ρ w hw r₀ r₁ => hBoxes j hj ρ w ⟨hw, r₀, r₁⟩)
      (fun j _ => ⟨hA₀ j, le_rfl, by have := hαδ.trans δF'; linarith [hA₁ j],
        by positivity, hS₀ j, by have := htδ.trans δF'; linarith [hS₁ j]⟩)
      (fun j hj ρ w hw _ _ A' => (hLevels A' j hj ρ w hw).2)
      (fun ν w _ _ _ => (bondEval (N := N) S ν (img h (base 0) 0 w)).differentiableAt)
    have hDiff := hG n d (LevelN[S]) hSizeGlobal base V V (fun _ => 0) B g A a₀ (fun _ => 0) s₀
      (fun j => (hVB j).gauge)
      (fun j hj ν w hw r₀ r₁ => ⟨(hData j hj ν w ⟨hw, r₀, r₁⟩).1,
        (hData j hj ν w ⟨hw, r₀, r₁⟩).2, hForms j hj.le ν w hw r₀ r₁⟩)
      (fun j hj ρ w hw r₀ r₁ => hBoxes j hj ρ w ⟨hw, r₀, r₁⟩)
      (fun j _ => ⟨hA₀ j, le_rfl, by have := hαδ.trans δG'; linarith [hA₁ j],
        by positivity, hS₀ j, by have := htδ.trans δG'; linarith [hS₁ j]⟩)
      (fun j hj w hw _ A' => hGauge A' j hj w hw)
      (fun _ _ _ => differentiableAt_const _)
      l hl x hx hR
    apply hDiff.congr_of_eventuallyEq
    have hNear (ρ : Fin 4) (z : Site (SequenceAverages.N0 S)) : ∀ᶠ A' in 𝓝 A,
        (∃ w, RB h n d 0 w ρ ∧ z = img h (base 0) 0 w) → ‖A' ρ z‖ ≤ R := by
      by_cases he : ∃ w, RB h n d 0 w ρ ∧ z = img h (base 0) 0 w
      · obtain ⟨w, hw, rfl⟩ := he
        have hCont : ContinuousAt (fun A' : Forms[S] => ‖A' ρ (img h (base 0) 0 w)‖) A :=
          (bondEval (N := N) S ρ (img h (base 0) 0 w)).continuous.continuousAt.norm
        filter_upwards [hCont.eventually_lt continuousAt_const (hA ρ w hw)] with A' hA' _
        exact hA'.le
      · exact Eventually.of_forall fun _ h => (he h).elim
    filter_upwards [eventually_all.2 fun ρ => eventually_all.2 (hNear ρ)] with A' hA'
    exact congrArg Units.val (hFactor A' (fun ρ w hw => hA' ρ _ ⟨w, hw, rfl⟩) l hl x hx hR)

/-- The quantitative levels and differentiability on the open chart. -/
theorem admissibleFactorData_chart_with_levels (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ C₁ : ℝ, 0 < δ ∧ 0 ≤ C₁ ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (U₀ : Cfg[S]), IsGField G U₀ →
      ∀ (n : ℕ), n ≤ S.k → ∀ (d : Fin 4) (c : Fin 4 → ℤ) (α t : ℝ),
      (∀ l, 4 * hS S + 4 ≤ LevelN[S] l) → 0 ≤ α → α ≤ δ → 0 ≤ t → t ≤ δ →
      let base := baseOf (hS S) S.mT S.k c n
      (∀ μ ν x, Lat (Lz (hS S)) 0 x → Rg (hS S) n d 0 x →
        Rg (hS S) n d 0 (x + Pi.single μ 1) → Rg (hS S) n d 0 (x + Pi.single ν 1) →
        Rg (hS S) n d 0 (x + Pi.single μ 1 + Pi.single ν 1) →
        hs ((plaq U₀ μ ν (img (hS S) (base 0) 0 x) : Mat) - 1) ≤ α * ((Lreal[hS S] ^ 2)⁻¹) ^ n) →
      ∀ (A : Forms[S]), (∀ ρ x, RB (hS S) n d 0 x ρ →
        ‖A ρ (img (hS S) (base 0) 0 x)‖ < t * (Lreal[hS S] ^ n)⁻¹) →
      AdmissibleChartLevels G S U₀ A n d c α t ∧
      ∀ l ≤ n, ∀ x, Lat (Lz (hS S)) l x → Rg (hS S) n d l x →
        (∃ Z : Mat, (admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ A) l).2
          (img (hS S) (base l) l x) = expU (Complex.I • Z) ∧
            ‖Z‖ ≤ C₁ * t * (Lreal[hS S] ^ (n - l))⁻¹) ∧
        DifferentiableAt ℂ (fun A' : Forms[S] =>
          ((admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ A') l).2
            (img (hS S) (base l) l x) : Mat)) A := by
  obtain ⟨δ, C₁, hδ, hC₁, hChart⟩ := admissibleFactorData_quantitative_chart G hGc h hh
  refine ⟨δ, C₁, hδ, hC₁, ?_⟩
  intro S hEq U₀ hU n hn d c α t hSize hα hαδ ht htδ _ hP A hA
  have h := hChart S hEq U₀ hU n hn d c α t (fun l _ => hSize l) hα hαδ ht htδ
    hP A (fun ρ x hx => (hA ρ x hx).le)
  refine ⟨h.1, fun l hl x hx hR => ?_⟩
  exact ⟨(h.2 l hl x hx hR).1, (h.2 l hl x hx hR).2 hSize hA⟩

/-- Uniform chart bounds and holomorphy of the canonical site factors. -/
theorem admissibleFactorData_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ C₁ : ℝ, 0 < δ ∧ 0 ≤ C₁ ∧ ∀ (S : SeqDom), hS S = h →
      ∀ (U₀ : Cfg[S]), IsGField G U₀ →
      ∀ (n : ℕ), n ≤ S.k → ∀ (d : Fin 4) (c : Fin 4 → ℤ) (α t : ℝ),
      (∀ l, 4 * hS S + 4 ≤ LevelN[S] l) → 0 ≤ α → α ≤ δ → 0 ≤ t → t ≤ δ →
      let base := baseOf (hS S) S.mT S.k c n
      (∀ μ ν x, Lat (Lz (hS S)) 0 x → Rg (hS S) n d 0 x →
        Rg (hS S) n d 0 (x + Pi.single μ 1) → Rg (hS S) n d 0 (x + Pi.single ν 1) →
        Rg (hS S) n d 0 (x + Pi.single μ 1 + Pi.single ν 1) →
        hs ((plaq U₀ μ ν (img (hS S) (base 0) 0 x) : Mat) - 1) ≤ α * ((Lreal[hS S] ^ 2)⁻¹) ^ n) →
      ∀ (A : Forms[S]), (∀ ρ x, RB (hS S) n d 0 x ρ →
        ‖A ρ (img (hS S) (base 0) 0 x)‖ < t * (Lreal[hS S] ^ n)⁻¹) →
      ∀ l ≤ n, ∀ x, Lat (Lz (hS S)) l x → Rg (hS S) n d l x →
        (∃ Z : Mat, (admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ A) l).2
          (img (hS S) (base l) l x) = expU (Complex.I • Z) ∧
            ‖Z‖ ≤ C₁ * t * (Lreal[hS S] ^ (n - l))⁻¹) ∧
        DifferentiableAt ℂ (fun A' : Forms[S] =>
          ((admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ A') l).2
            (img (hS S) (base l) l x) : Mat)) A := by
  obtain ⟨δ, C₁, hδ, hC₁, hChart⟩ := admissibleFactorData_chart_with_levels G hGc h hh
  refine ⟨δ, C₁, hδ, hC₁, ?_⟩
  intro S hEq U₀ hU n hn d c α t hSize hα hαδ ht htδ _ hP A hA
  exact (hChart S hEq U₀ hU n hn d c α t hSize hα hαδ ht htδ hP A hA).2

/-- The positive averaging regions and their plaquette bounds for
the determining-block charts. -/
structure AdmissibilityPlaquettesOn (S : SeqDom) (U₀ : Cfg[S])
    (W : Set (Site (SequenceAverages.N0 S))) (α : ℝ) : Prop where
  region : ∀ {n : ℕ}, 0 < n → ∀ y ∈ S.toDomSeq.Ω n, ∀ z : Fin 4 → ℤ,
    Rg (hS S) n 0 0 z → y + (fun ν => ((z ν : ℤ) : ZMod (SequenceAverages.N0 S))) ∈ W
  bound : ∀ j ≤ S.k, ∀ μ ν x, μ ≠ ν → PlaqIn (W ∩ (S.ef ⁻¹' S.Ω j)) μ ν x →
    hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j)^2

/-- Whole-torus field regularity supplies the chart plaquettes. -/
theorem AdmissibilityPlaquettesOn.of_regular {G : GaugeGroup N} (hG : G.LieInput)
    (S : SeqDom) (U₀ : Cfg[S]) (α : ℝ) (hU : RegularField S hG U₀ α) :
    AdmissibilityPlaquettesOn S U₀ Set.univ α :=
  ⟨fun _ _ _ _ _ => Set.mem_univ _, by simpa only [Set.univ_inter] using fun j hj => (hU.2 j hj).1⟩

theorem no_distinct_plaquette_in_zero_region (h : ℕ) {d μ ν : Fin 4} (hμν : μ ≠ ν)
    (x : Fin 4 → ℤ) (hx : Rg h 0 d 0 x)
    (hμ : Rg h 0 d 0 (x + Pi.single μ 1)) (hν : Rg h 0 d 0 (x + Pi.single ν 1)) : False := by
  have hZero (κ : Fin 4) (hκ : κ ≠ d) (z : Fin 4 → ℤ) (hz : Rg h 0 d 0 z) : z κ = 0 := by
    have H := hz κ
    simp only [Hw_self,neg_zero,hκ,false_or,ite_false] at H
    exact le_antisymm H.2 H.1
  by_cases hμ₀ : μ = d
  · have hν₀ : ν ≠ d := fun h => hμν (hμ₀.trans h.symm)
    have h := hZero ν hν₀ _ hν
    rw [Pi.add_apply,Pi.single_eq_same,hZero ν hν₀ x hx,zero_add] at h
    exact one_ne_zero h
  · have h := hZero μ hμ₀ _ hμ
    rw [Pi.add_apply,Pi.single_eq_same,hZero μ hμ₀ x hx,zero_add] at h
    exact one_ne_zero h

/-- The full physical chart of a coarse centre from the plaquettes of
its averaging region. -/
theorem admissibleFactorData_weighted_chart_at_of_local_plaquettes (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ C₁ : ℝ, 0 < δ ∧ 0 ≤ C₁ ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ LevelN[S] l) →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (U₀ : Cfg[S]) (α t : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      LatticeKappa.IsGField G U₀ →
      ∀ W : Set (Site (SequenceAverages.N0 S)), AdmissibilityPlaquettesOn S U₀ W α →
      0 ≤ t → (S.L : ℝ) * t ≤ δ →
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < t) →
      ∀ n ≤ S.k, ∀ y : Site (LevelN[S] n), levelPoint S n y ∈ S.Ω n →
        (∃ c : Fin 4 → ℤ, baseOf (hS S) S.mT S.k c n n = y ∧
          AdmissibleChartLevels G S U₀ (aC S • A) n 0 c ((S.L : ℝ) ^ 2 * α) ((S.L : ℝ) * t)) ∧
        (∃ Z : Mat, (admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ (aC S • A)) n).2 y =
          expU (Complex.I • Z) ∧ ‖Z‖ ≤ C₁ * ((S.L : ℝ) * t)) ∧
        DifferentiableAt ℂ (fun A' : Forms[S] =>
          ((admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ (aC S • A')) n).2 y : Mat)) A := by
  obtain ⟨δ, C₁, hδ, hC₁, hChart⟩ := admissibleFactorData_chart_with_levels G hGc h hh
  refine ⟨δ, C₁, hδ, hC₁, ?_⟩
  intro S hEq hSize hRM U₀ α t hα hαδ hU W hLocal ht htδ A hA n hn y hyΩ
  let hS₀ := hS S
  let p := levelPoint S n y
  let y₀ := crd S 0 p
  have hy : p ∈ S.TL n := levelPoint_mem_lattice S hn y
  have hFine : S.ef y₀ = p :=
    BlockFormDirichlet.LayerBump.ef_crd0 S (T_zero_of_mem S hy)
  have hLat : Blocks.InLat S.L n y₀ := by
    apply (inLat_iff S.Lpos (N0_eq S) y₀).2
    change S.ef y₀ ∈ S.TL n
    rwa [hFine]
  have hΩ : y₀ ∈ S.toDomSeq.Ω n := by
    change S.ef y₀ ∈ S.Ω n
    rw [hFine]
    exact hyΩ
  let c := c0Of S hLat
  let base := baseOf hS₀ S.mT S.k c n
  have hBase₀ : base 0 = y₀ := baseOf_zero S hLat
  have hTopCr : crd S n p = y := by
    have hinj : Function.Injective (levelPoint S n) := by
      apply emb_injective S.Lpos
      simp only [nn, ← L_eq]
    exact hinj (levelPoint_crd S hn hy)
  have hTopBase : base n = y := by
    have he : base n = crd S n (S.ef y₀) := (crd_ef S hn hLat).symm
    rwa [hFine, hTopCr] at he
  have hFinal : img hS₀ (base n) n 0 = y := by
    rw [img, show qt hS₀ n 0 = 0 by funext i; simp [qt], ofs_zero]
    exact hTopBase
  have hReg (x : Fin 4 → ℤ) (hx : Rg hS₀ n 0 0 x) :
      n ≤ S.toDomSeq.sc (img hS₀ (base 0) 0 x) + 1 := by
    rw [hBase₀, SFBounds.img_zero]
    exact region_scale_gen hRM hΩ x hx
  have hOnΩ (hn₀ : 0 < n) (x : Fin 4 → ℤ) (hx : Rg hS₀ n 0 0 x) :
      img hS₀ (base 0) 0 x ∈ W ∩ (S.ef ⁻¹' S.Ω (n - 1)) := by
    constructor
    · rw [hBase₀,SFBounds.img_zero]
      exact hLocal.region hn₀ y₀ hΩ x hx
    · exact (S.toDomSeq.mem_iff _ _).2 (by have := hReg x hx; omega)
  have hstep (x : Fin 4 → ℤ) (μ : Fin 4) :
      img hS₀ (base 0) 0 (x + Pi.single μ 1) = img hS₀ (base 0) 0 x + unit _ μ := by
    simpa only [pow_zero, one_smul] using (img_unit (base 0) (x := x) (k := 0)
      (by intro i; simp) μ).symm
  have hL : 1 ≤ (S.L : ℝ) := by exact_mod_cast (by have := S.three_le_L; omega : 1 ≤ S.L)
  have hLpos : 0 < (S.L : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hCast : Lreal[hS₀] = (S.L : ℝ) := by exact_mod_cast (L_eq S).symm
  have hScale : ((S.L : ℝ) ^ (n - 1))⁻¹ ≤ (S.L : ℝ) * ((S.L : ℝ) ^ n)⁻¹ := by
    have hPow : (S.L : ℝ) ^ n ≤ (S.L : ℝ) * (S.L : ℝ) ^ (n - 1) := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hL (by omega)
    rw [inv_eq_one_div, ← div_eq_mul_inv]
    exact (div_le_div_iff₀ (pow_pos hLpos _) (pow_pos hLpos _)).2 (by simpa using hPow)
  have hP (μ ν x) (_ : Lat (Lz hS₀) 0 x) (hx : Rg hS₀ n 0 0 x)
      (hxμ : Rg hS₀ n 0 0 (x + Pi.single μ 1)) (hxν : Rg hS₀ n 0 0 (x + Pi.single ν 1))
      (hxμν : Rg hS₀ n 0 0 (x + Pi.single μ 1 + Pi.single ν 1)) :
      hs ((plaq U₀ μ ν (img hS₀ (base 0) 0 x) : Mat) - 1) ≤
        ((S.L : ℝ) ^ 2 * α) * ((Lreal[hS₀] ^ 2)⁻¹) ^ n := by
    by_cases hEq : μ = ν
    · subst ν
      rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      positivity
    · have hn₀ : 0 < n := by
        by_contra! hn₀
        have hnEq : n = 0 := by omega
        subst n
        exact no_distinct_plaquette_in_zero_region hS₀ hEq x hx hxμ hxν
      have hPlaq : PlaqIn (W ∩ (S.ef ⁻¹' S.Ω (n - 1))) μ ν (img hS₀ (base 0) 0 x) := by
        refine ⟨hOnΩ hn₀ x hx, ?_, ?_, ?_⟩
        · rw [← hstep]; exact hOnΩ hn₀ _ hxμ
        · rw [← hstep]; exact hOnΩ hn₀ _ hxν
        · rw [← hstep, ← hstep]; exact hOnΩ hn₀ _ hxμν
      have hIdent : a0 S / sp S.L S.k (n - 1) = ((S.L : ℝ) ^ (n - 1))⁻¹ := by
        change eta S.L S.k / ((S.L : ℝ) ^ (n - 1) * eta S.L S.k) = _
        field_simp [(a0_pos S).ne']
      have hm := hLocal.bound (n - 1) (by omega) _ _ _ hEq hPlaq
      rw [hIdent] at hm
      refine hm.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hScale 2) hα).trans ?_)
      have hPowEq : (((S.L : ℝ) ^ 2)⁻¹) ^ n = (((S.L : ℝ) ^ n)⁻¹) ^ 2 := by
        calc
          _ = ((S.L : ℝ) ^ (2 * n))⁻¹ := by rw [inv_pow, pow_mul]
          _ = _ := by rw [Nat.mul_comm, pow_mul, inv_pow]
      rw [hCast, hPowEq, mul_pow]
      exact le_of_eq (by ring)
  have hMove (μ x) (hx : RB hS₀ n 0 0 x μ) :
      ‖(aC S • A) μ (img hS₀ (base 0) 0 x)‖ < ((S.L : ℝ) * t) * (Lreal[hS₀] ^ n)⁻¹ := by
    let z := img hS₀ (base 0) 0 x
    have hReg' : n ≤ S.toDomSeq.sc z + 1 := hReg x hx.2.1
    have hz : n - 1 ≤ S.toDomSeq.sc z := by omega
    have hp : ((S.L : ℝ) ^ S.toDomSeq.sc z)⁻¹ ≤ ((S.L : ℝ) ^ (n - 1))⁻¹ :=
      inv_anti₀ (pow_pos hLpos _) (pow_le_pow_right₀ hL hz)
    have hWeight : ‖(aC S • A) μ z‖ =
        ((S.L : ℝ) ^ S.toDomSeq.sc z)⁻¹ * (vectorBlockSpacing S z * ‖A μ z‖) := by
      change ‖aC S • A μ z‖ = _
      rw [norm_smul, aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
      unfold vectorBlockSpacing
      field_simp
    rw [hWeight, hCast]
    calc
      _ < ((S.L : ℝ) ^ S.toDomSeq.sc z)⁻¹ * t :=
        mul_lt_mul_of_pos_left (hA μ z) (by positivity)
      _ ≤ ((S.L : ℝ) * ((S.L : ℝ) ^ n)⁻¹) * t := mul_le_mul_of_nonneg_right (hp.trans hScale) ht
      _ = _ := by ring
  have hTop : Rg hS₀ n 0 n 0 := by
    have hH : Hw hS₀ n n = 0 := by simp [Hw]
    have hPow := pow_nonneg (Lz_pos hS₀).le n
    intro σ
    simp only [Pi.zero_apply, hH, neg_zero, add_zero, or_self]
    split_ifs <;> constructor <;> linarith
  obtain ⟨hChartLevels, hCSite⟩ := hChart S hEq U₀ hU n hn 0 c
    ((S.L : ℝ) ^ 2 * α) ((S.L : ℝ) * t) hSize (by positivity) hαδ (by positivity) htδ
    hP (aC S • A) hMove
  obtain ⟨hNorm, hDiff⟩ := hCSite n le_rfl 0 (by intro i; simp) hTop
  rw [hFinal] at hNorm hDiff
  refine ⟨⟨c, hTopBase, hChartLevels⟩, by simpa using hNorm, ?_⟩
  exact hDiff.comp A ((aC S • ContinuousLinearMap.id ℂ (Forms[S])).differentiableAt)

/-- The full physical chart of a coarse centre lying in its layer domain. -/
theorem admissibleFactorData_weighted_chart_at (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ C₁ : ℝ, 0 < δ ∧ 0 ≤ C₁ ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ LevelN[S] l) →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (U₀ : Cfg[S]) (α t : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      RegularField S hG U₀ α → 0 ≤ t → (S.L : ℝ) * t ≤ δ →
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < t) →
      ∀ n ≤ S.k, ∀ y : Site (LevelN[S] n), levelPoint S n y ∈ S.Ω n →
        (∃ c : Fin 4 → ℤ, baseOf (hS S) S.mT S.k c n n = y ∧
          AdmissibleChartLevels G S U₀ (aC S • A) n 0 c ((S.L : ℝ) ^ 2 * α) ((S.L : ℝ) * t)) ∧
        (∃ Z : Mat, (admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ (aC S • A)) n).2 y =
          expU (Complex.I • Z) ∧ ‖Z‖ ≤ C₁ * ((S.L : ℝ) * t)) ∧
        DifferentiableAt ℂ (fun A' : Forms[S] =>
          ((admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ (aC S • A')) n).2 y : Mat)) A := by
  obtain ⟨δ,C₁,hδ,hC₁,hChart⟩ := admissibleFactorData_weighted_chart_at_of_local_plaquettes G hGc h hh
  refine ⟨δ,C₁,hδ,hC₁,?_⟩
  intro S hS hSize hRM U₀ α t hα hαδ hU
  exact hChart S hS hSize hRM U₀ α t hα hαδ hU.1 Set.univ (AdmissibilityPlaquettesOn.of_regular hG S U₀ α hU)

/-- The canonical factor at a determining point has the same weighted
holomorphic chart when its local plaquette bounds are supplied. -/
theorem admissibleFactorData_determining_chart_of_local_plaquettes (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ C₁ : ℝ, 0 < δ ∧ 0 ≤ C₁ ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ LevelN[S] l) →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (U₀ : Cfg[S]) (α t : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      LatticeKappa.IsGField G U₀ →
      ∀ W : Set (Site (SequenceAverages.N0 S)), AdmissibilityPlaquettesOn S U₀ W α →
      0 ≤ t → (S.L : ℝ) * t ≤ δ →
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < t) →
      ∀ y : BPt S,
        (∃ Z : Mat, (admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ (aC S • A)) y.val.1).2
          (crd S y.val.1 y.val.2) = expU (Complex.I • Z) ∧ ‖Z‖ ≤ C₁ * ((S.L : ℝ) * t)) ∧
        DifferentiableAt ℂ (fun A' : Forms[S] =>
          ((admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ (aC S • A')) y.val.1).2
            (crd S y.val.1 y.val.2) : Mat)) A := by
  obtain ⟨δ, C₁, hδ, hC₁, hChart⟩ := admissibleFactorData_weighted_chart_at_of_local_plaquettes G hGc h hh
  refine ⟨δ, C₁, hδ, hC₁, ?_⟩
  intro S hEq hSize hRM U₀ α t hα hαδ hU W hLocal ht htδ A hA y
  have hΩ : levelPoint S y.val.1 (crd S y.val.1 y.val.2) ∈ S.Ω y.val.1 := by
    rw [levelPoint_crd S y.property.1 y.property.2.1.2]
    exact y.property.2.1.1
  exact (hChart S hEq hSize hRM U₀ α t hα hαδ hU W hLocal ht htδ A hA
    y.val.1 y.property.1 (crd S y.val.1 y.val.2) hΩ).2

/-- The canonical factor at a determining point is holomorphic on the
physical weighted chart and has a logarithm bounded by the input size. -/
theorem admissibleFactorData_determining_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ C₁ : ℝ, 0 < δ ∧ 0 ≤ C₁ ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ LevelN[S] l) →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (U₀ : Cfg[S]) (α t : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      RegularField S hG U₀ α → 0 ≤ t → (S.L : ℝ) * t ≤ δ →
      ∀ (A : Forms[S]), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < t) →
      ∀ y : BPt S,
        (∃ Z : Mat, (admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ (aC S • A)) y.val.1).2
          (crd S y.val.1 y.val.2) = expU (Complex.I • Z) ∧ ‖Z‖ ≤ C₁ * ((S.L : ℝ) * t)) ∧
        DifferentiableAt ℂ (fun A' : Forms[S] =>
          ((admissibleFactorData S .mean U₀ (AverageHolo.moveC U₀ (aC S • A')) y.val.1).2
            (crd S y.val.1 y.val.2) : Mat)) A := by
  obtain ⟨δ,C₁,hδ,hC₁,hChart⟩ := admissibleFactorData_determining_chart_of_local_plaquettes G hGc h hh
  refine ⟨δ,C₁,hδ,hC₁,?_⟩
  intro S hS hSize hRM U₀ α t hα hαδ hU
  exact hChart S hS hSize hRM U₀ α t hα hαδ hU.1 Set.univ (AdmissibilityPlaquettesOn.of_regular hG S U₀ α hU)

end GaugeChart

end

end CoreLean.RetainedGauge
