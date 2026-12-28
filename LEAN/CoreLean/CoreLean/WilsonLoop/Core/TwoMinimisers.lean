module

public import CoreLean.WilsonLoop.Core.AxialMinimiser
public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Core.LocalisedComparison
public import CoreLean.WilsonLoop.Core.LocalisedPlaquettes
public import CoreLean.WilsonLoop.Core.MeanTransport
public import CoreLean.WilsonLoop.Core.Minimiser

@[expose] public section

/-!
# Two minimisers with averages which are close near a set

Core, `lem:two-minimisers`(ii), as the proof of `lem:old-tests` uses it three times.  Two minimisers in the axial gauge, of two sequences of domains and on two supports, are compared on a set `A`
which lies in the support of a third sequence `D'` with smaller domains.  If their averages at the layers of `D'` differ by at most `β₂`, and by at most `β₁` at the bonds near `A`, then the two
fields differ on `A` by at most `C (β₁ + e^{-δ d} β₂)`, for the distance `d` of the other bonds.

The proof uses one further minimiser: that of `D'` for the averages of the second field at the bonds near `A`, and of the first field at the other bonds.  It is compared with the first field, from
whose averages its data differ only near `A`, and with the second field, from whose averages they differ only far from `A`.

The main result is `MinimiserConstants.exists_norm_sub_le_of_close`.
-/

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ}

/-- **Two minimisers with averages which are close near a set** (see the head of the file). -/
theorem exists_norm_sub_le_of_close [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ (e₀ R₀ : ℕ) (δ C : ℝ), 0 < δ ∧ 0 < C ∧ ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∃ c > (0 : ℝ),
    ∀ {S : Scales} {e₁ e₂ e' : ℕ} {he₁ : e₁ ≤ S.mT} {he₂ : e₂ ≤ S.mT} {he' : e' ≤ S.mT} {R₁ R₂ R' : ℕ} [NeZero R₁] [NeZero R₂] [NeZero R']
      (D₁ : DomainSeq S e₁ he₁ R₁) (D₂ : DomainSeq S e₂ he₂ R₂) (D' : DomainSeq S e' he' R'), K.Fits D₁ → K.Fits D₂ → K.Fits D' →
      (∀ i, D'.Ω i ⊆ D₁.Ω i) → (∀ i, D'.Ω i ⊆ D₂.Ω i) →
    ∀ {h₁ h₂ h' : K.eM₁ ≤ S.mT + S.k} (W₁ : D₁.Support K.eM₁ h₁ K.R₂) (W₂ : D₂.Support K.eM₁ h₂ K.R₂) (W' : D'.Support K.eM₁ h' K.R₂),
      W'.sites ⊆ W₁.sites → W'.sites ⊆ W₂.sites →
    ∀ {V₁ V₂ : Data G S}, IsRegularData hr D₁ W₁.sites V₁ c → IsRegularData hr D₂ W₂.sites V₂ c →
    ∀ {F₁ F₂ : GField G S.size},
      F₁ = (axialMinimiser hr D₁ W₁.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₁).extend V₁.background →
      F₂ = (axialMinimiser hr D₂ W₂.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₂).extend V₂.background →
    ∀ {A : Finset (Site S.size)}, A ⊆ W'.sites → ∀ {J : ℕ}, D'.Ω (J + 1) = ∅ → ∀ {d β₁ β₂ : ℝ}, 0 ≤ d → 0 ≤ β₁ → β₁ ≤ β₂ → β₂ ≤ c →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W'.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W'.sites →
        ‖((fieldAverage S hr i hi F₁ b.1 b.2 : GLN) : Mat) - (fieldAverage S hr i hi F₂ b.1 b.2 : GLN)‖ ≤ β₂ ∧
        (‖((fieldAverage S hr i hi F₁ b.1 b.2 : GLN) : Mat) - (fieldAverage S hr i hi F₂ b.1 b.2 : GLN)‖ ≤ β₁ ∨
          ∀ w ∈ A, (d + 2) * (S.L : ℝ) ^ J ≤ dinf w ((S.cells i hi).centre b.2))) →
    (∀ {n : ℕ} (hn : n ≤ S.k) (b : Fin 4 × Site (S.cellNum n)), (∀ x ∈ S.bondCells hn b, n ≤ D'.toDomSeq.sc x) →
      (∀ x ∈ S.bondCells hn b, (S.cells _ (D'.toDomSeq.sc_le x)).sites ((S.cells _ (D'.toDomSeq.sc_le x)).cubeOf x) ⊆ A) →
      ‖((fieldAverage S hr n hn F₁ b.1 b.2 : GLN) : Mat) - (fieldAverage S hr n hn F₂ b.1 b.2 : GLN)‖ ≤ C * (β₁ + Real.exp (-δ * d) * β₂)) ∧
    ∀ (μ ν : Fin 4) (x : Site S.size) (l : ℕ), l ≤ S.k → plaqCorners x μ ν ⊆ A ∩ D'.Ω l →
      |hs (((CoreLean.plaq F₁.toConfig μ ν x : GLN) : Mat) - 1) - hs (((CoreLean.plaq F₂.toConfig μ ν x : GLN) : Mat) - 1)| ≤
        C * (β₁ + Real.exp (-δ * d) * β₂) * (S.spacing 0 / S.spacing l) ^ 2 := by
  obtain ⟨m₁, Ra, Qa, aa, βa, δa, Ca, -, -, hRa, haa, hβa, hδa, hCa, Ha⟩ := DomainSeq.exists_comparison_fieldAverage (N := N) hG hr L 2
  obtain ⟨m₂, Rb, Qb, ab, βb, δb, Cb, -, -, hRb, hab, hβb, hδb, hCb, Hb⟩ := DomainSeq.exists_comparison_plaqDev_of_dinf (N := N) hG hr L 2
  obtain ⟨r₂, C₂, hr₂, hC₂, Hreg⟩ := DomainSeq.exists_isRegularData_of_fieldAverage_close (N := N) hG hr L
  have hδ : 0 < min δa δb / 2 := half_pos (lt_min hδa hδb)
  refine ⟨m₁ + Qa + (m₂ + Qb) + 1, Ra + Rb + 6, min δa δb / 2, max Ca Cb, hδ, lt_max_of_lt_left hCa, fun K hK hKe hKR => ?_⟩
  have hB0 := K.B₃_pos
  -- the constant of the data: `T c` bounds the plaquettes and the difference, `C₂ T c` the new data
  set T : ℝ := 2 * ((L : ℝ) ^ 2 * K.B₃) + 2 with hT
  have hT1 : 1 ≤ T := by
    have h : 0 ≤ (L : ℝ) ^ 2 * K.B₃ := by positivity
    linarith only [hT, h]
  have hT0 : 0 < T := one_pos.trans_le hT1
  have hC₂0 : 0 < C₂ := one_pos.trans_le hC₂
  set q : ℝ := min K.a₁v (min aa ab / K.B₃) with hq
  have hq0 : 0 < q := lt_min K.a₁v_pos (div_pos (lt_min haa hab) hB0)
  set c : ℝ := min (min βa βb) (min (r₂ / T) (q / (C₂ * T))) with hc
  have hc0 : 0 < c := lt_min (lt_min hβa hβb) (lt_min (div_pos hr₂ hT0) (div_pos hq0 (mul_pos hC₂0 hT0)))
  have hcβa : c ≤ βa := (min_le_left _ _).trans (min_le_left _ _)
  have hcβb : c ≤ βb := (min_le_left _ _).trans (min_le_right _ _)
  have hcr : T * c ≤ r₂ := by
    rw [mul_comm]; exact (le_div_iff₀ hT0).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hcq : C₂ * (T * c) ≤ q := by
    rw [← mul_assoc, mul_comm]; exact (le_div_iff₀ (mul_pos hC₂0 hT0)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hcq' : c ≤ q := (le_mul_of_one_le_left hc0.le (one_le_mul_of_one_le_of_one_le hC₂ hT1)).trans ((mul_assoc _ _ _).trans_le hcq)
  refine ⟨c, hc0, ?_⟩
  intro S e₁ e₂ e' he₁ he₂ he' R₁ R₂ R' _ _ _ D₁ D₂ D' hF₁ hF₂ hF' h₁D h₂D h₁ h₂ h' W₁ W₂ W' hW₁ hW₂ V₁ V₂ hV₁ hV₂ F₁ F₂ hFe₁ hFe₂ A hA J hJ d β₁ β₂ hd hβ₁ hβ₁₂ hβ₂ hdiff
  obtain rfl := hF₁.L_eq
  have hβ₂0 : 0 ≤ β₂ := hβ₁.trans hβ₁₂
  have h3L := S.three_le_L
  have hLp : 0 < S.L := S.L_pos
  have hKR21 := K.twentyOne_mul_le_R₂
  have hple : ∀ {a b : ℕ}, a ≤ b → S.L ^ a ≤ S.L ^ b := fun h => Nat.pow_le_pow_right hLp h
  have hR2 : 2 ≤ K.R₂ * S.L ^ K.eM₁ := (by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos hLp _))
  have hBa : K.B₃ * K.a₁v < K.a₀v := by
    have h1 := K.two_mul_B₃_mul_a₁v_le
    have h2 : 0 < K.B₃ * K.a₁v := mul_pos hB0 K.a₁v_pos
    linarith only [h1, h2]
  have hBq : K.B₃ * q ≤ min aa ab := (mul_le_mul_of_nonneg_left (min_le_right _ _) hB0.le).trans_eq (mul_div_cancel₀ _ hB0.ne')
  -- the minimiser of regular data
  have hMin : ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (_ : K.Fits D) {h : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ h K.R₂) {V : Data G S} {ε : ℝ},
      0 ≤ ε → ε ≤ q → IsRegularData hr D W.sites V ε →
      IsCritical hr D W.sites hG K.a₀v V (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V) ∧
      axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V ∈ regularFields D W.sites hG (K.B₃ * ε) ∧
      D.IsAxialGaugeOn W.sites (TransportRule.mean S hr hG) hr V (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V) := by
    intro e he R _ D hD h W V ε hε hεq hV
    have hεa : ε ≤ K.a₁v := hεq.trans (min_le_left _ _)
    have hRM := hD.four_mul_L_le
    have hRM2 := hD.two_mul_L_le
    have hO : MinimalOrbit hr D W.sites hG K.a₀v K.a₁v K.B₃ := hK D hD h W
    have hWL := W.containsLayerBlocks hRM2 hR2
    have hWO := W.containsΩOneBonds (by omega : 0 < K.R₂)
    obtain ⟨hmin, hax⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := TransportRule.mean S hr hG) hRM2 hWL hWO hO K.a₁v_pos.le (hV.mono hεa)
    have hreg := axialMinimiser_mem_regularFields (𝔱 := TransportRule.mean S hr hG) hRM2 hWL hWO hO hε hεa hV
    exact ⟨hmin.isCritical hRM (W.supportCollar hR2) K.a₀v_pos K.a₀v_le_regAvgSmallConst hBa K.B₃_mul_a₁v_le_criticalMarginConst
      (regularFields_mono (mul_le_mul_of_nonneg_left hεa hB0.le) hreg), hreg, hax⟩
  have hreg' : ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W : Finset (Site S.size)} {U : SupportField G W} {ε : ℝ}, ε ≤ q →
      U ∈ regularFields D W hG (K.B₃ * ε) → U ∈ regularFields D W hG aa ∧ U ∈ regularFields D W hG ab := fun h hU =>
    have h1 := (mul_le_mul_of_nonneg_left h hB0.le).trans hBq
    ⟨regularFields_mono (h1.trans (min_le_left _ _)) hU, regularFields_mono (h1.trans (min_le_right _ _)) hU⟩
  obtain ⟨hc₁, hr₁, hx₁⟩ := hMin D₁ hF₁ W₁ hc0.le hcq' hV₁
  obtain ⟨hc₂, hr₂', hx₂⟩ := hMin D₂ hF₂ W₂ hc0.le hcq' hV₂
  -- the data of the third minimiser
  set near : ∀ i, i ≤ S.k → Fin 4 × Site (S.cellNum i) → Prop := fun i hi b =>
    ¬ ∀ w ∈ A, (d + 2) * (S.L : ℝ) ^ J ≤ dinf w ((S.cells i hi).centre b.2) with hnear
  set V' : Data G S := fun i μ y => if hi : i ≤ S.k then (if near i hi (μ, y) then fieldAverage S hr i hi F₂ μ y else fieldAverage S hr i hi F₁ μ y) else 1 with hV'
  have hVn : ∀ {i} (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)), near i hi b → V' i b.1 b.2 = fieldAverage S hr i hi F₂ b.1 b.2 := fun hi b h => by
    simp only [hV', dite_eq_left hi]; exact ite_eq_left h
  have hVf : ∀ {i} (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)), ¬ near i hi b → V' i b.1 b.2 = fieldAverage S hr i hi F₁ b.1 b.2 := fun hi b h => by
    simp only [hV', dite_eq_left hi]; exact ite_eq_right h
  have hd₁ : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W'.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W'.sites →
      ‖((fieldAverage S hr i hi F₁ b.1 b.2 : GLN) : Mat) - (V' i b.1 b.2 : GLN)‖ ≤ β₁ := fun i hi b hb h1 h2 => by
    by_cases h : near i hi b
    · rw [hVn hi b h]
      exact (hdiff i hi b hb h1 h2).2.resolve_right h
    · rw [hVf hi b h, sub_self, norm_zero]; exact hβ₁
  have hd₂ : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W'.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W'.sites →
      ‖((fieldAverage S hr i hi F₂ b.1 b.2 : GLN) : Mat) - (V' i b.1 b.2 : GLN)‖ ≤ β₂ := fun i hi b hb h1 h2 => by
    by_cases h : near i hi b
    · rw [hVn hi b h, sub_self, norm_zero]; exact hβ₂0
    · rw [hVf hi b h, ← norm_neg, neg_sub]; exact (hdiff i hi b hb h1 h2).1
  have hf₂ : ∀ i (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)), fieldAverage S hr i hi F₂ b.1 b.2 ≠ V' i b.1 b.2 →
      ∀ w ∈ A, (d + 2) * (S.L : ℝ) ^ J ≤ dinf w ((S.cells i hi).centre b.2) := fun i hi b h => by
    by_contra h1
    exact h (hVn hi b h1).symm
  have hBc : 0 ≤ K.B₃ * c := (mul_pos hB0 hc0).le
  have hV'r : IsRegularData hr D' W'.sites V' (C₂ * (T * c)) :=
    Hreg rfl (D := D₁) (D' := D') hF'.two_mul_L_le h₁D W' (by omega) (by omega) hW₁ hBc hr₁.1 V₁.background V' hβ₁ (hFe₁ ▸ hd₁)
      (by have : T * c = 2 * ((S.L : ℝ) ^ 2 * (K.B₃ * c)) + 2 * c := by rw [hT]; ring
          linarith only [this, hc0])
      (by have h1 : 2 * c ≤ T * c := mul_le_mul_of_nonneg_right (by have h : 0 ≤ (S.L : ℝ) ^ 2 * K.B₃ := by positivity
                                                                    linarith only [hT, h]) hc0.le
          linarith only [h1, hβ₁₂, hβ₂]) hcr
  obtain ⟨hc₃, hr₃, hx₃⟩ := hMin D' hF' W' (mul_nonneg hC₂0.le (mul_nonneg hT0.le hc0.le)) hcq hV'r
  set Z := (axialMinimiser hr D' W'.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V').extend V'.background with hZ
  have hr₁' := hreg' hcq' hr₁
  have hr₂'' := hreg' hcq' hr₂'
  have hr₃' := hreg' hcq hr₃
  have hmT : ∀ {m : ℕ}, m ≤ K.eM₁ → 10 * S.L ^ m < S.L ^ S.mT := fun h => (Nat.mul_le_mul_left 10 (hple h)).trans_lt hF'.ten_mul_lt
  have hreb : ∀ {R m : ℕ}, R ≤ K.R₂ → m ≤ K.eM₁ → R ≤ R' * S.L ^ (e' - m) := fun h1 h2 =>
    h1.trans (hF'.le_reblock_R.trans (Nat.mul_le_mul_left _ (hple (by omega))))
  have hea : m₁ ≤ K.eM₁ := by omega
  have heb : m₂ ≤ K.eM₁ := by omega
  -- the factor `e^{-δ d}`
  have hexp : ∀ {δ' : ℝ}, min δa δb ≤ δ' → Real.exp (-(δ' / 2) * d) ≤ Real.exp (-(min δa δb / 2) * d) := fun h =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith only [h]) hd)
  have hE0 : 0 ≤ Real.exp (-(min δa δb / 2) * d) * β₂ := mul_nonneg (Real.exp_pos _).le hβ₂0
  have hsum : ∀ {C' δ' : ℝ}, 0 < C' → C' ≤ max Ca Cb → min δa δb ≤ δ' →
      C' * (Real.exp (-(δ' / 2) * 0) * β₁) + C' * (Real.exp (-(δ' / 2) * d) * β₂) ≤ max Ca Cb * (β₁ + Real.exp (-(min δa δb / 2) * d) * β₂) := fun {C' δ'} h0 h1 h2 => by
    rw [mul_zero, Real.exp_zero, one_mul, ← mul_add]
    exact mul_le_mul h1 (add_le_add_right (mul_le_mul_of_nonneg_right (hexp h2) hβ₂0) _)
      (add_nonneg hβ₁ (mul_nonneg (Real.exp_pos _).le hβ₂0)) (h0.le.trans h1)
  refine ⟨fun {n} hn b hsc hcell => ?_, fun μ ν x l hl hx => ?_⟩
  · have k₁ := Ha rfl (hmT hea) D₁ D' (hea.trans hF'.eM₁_le) ((by omega : Qa ≤ K.eM₁).trans hF'.eM₁_le) (hreb (by omega) hea) hF₁.two_mul_L_le h₁D
      (W₁.supportCollar hR2) (W'.mono (heM₁ := hea.trans h') hea (by omega)) hW₁ hc₁ hr₁'.1 hx₁ hc₃ hr₃'.1 hx₃ hβ₁ (hβ₁₂.trans (hβ₂.trans hcβa))
      (by exact hFe₁ ▸ hd₁) hJ hn b hsc (fun x hx => (hcell x hx).trans hA) 0 le_rfl (fun h => absurd h (lt_irrefl _))
    have k₂ := Ha rfl (hmT hea) D₂ D' (hea.trans hF'.eM₁_le) ((by omega : Qa ≤ K.eM₁).trans hF'.eM₁_le) (hreb (by omega) hea) hF₂.two_mul_L_le h₂D
      (W₂.supportCollar hR2) (W'.mono (heM₁ := hea.trans h') hea (by omega)) hW₂ hc₂ hr₂''.1 hx₂ hc₃ hr₃'.1 hx₃ hβ₂0 (hβ₂.trans hcβa)
      (by exact hFe₂ ▸ hd₂) hJ hn b hsc (fun x hx => (hcell x hx).trans hA) d hd
      (fun _ x hx i hi b' _ _ _ h w hw => hf₂ i hi b' (by rw [hFe₂]; exact h) w (hcell x hx (CubeGrid.mem_sites.2 hw)))
    rw [← hFe₁] at k₁
    rw [← hFe₂] at k₂
    have hnm : ∀ X Y : G.carrier, ‖((X * Y⁻¹ : G.carrier) : GLN).val - 1‖ = ‖((X : GLN) : Mat) - (Y : GLN)‖ := fun X Y => by
      rw [Subgroup.coe_mul, Subgroup.coe_inv]
      exact LatticeKappa.norm_mul_inv_sub_one'' (G.unitary _ Y.2)
    rw [hnm] at k₁ k₂
    rw [norm_sub_rev] at k₁
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add k₁ k₂).trans (hsum hCa (le_max_left _ _) (min_le_left _ _)))
  · have k₁ := Hb rfl (hmT heb) D₁ D' (heb.trans hF'.eM₁_le) ((by omega : Qb ≤ K.eM₁).trans hF'.eM₁_le) (hreb (by omega) heb) hF₁.two_mul_L_le h₁D
      (W₁.supportCollar hR2) (W'.mono (heM₁ := heb.trans h') heb (by omega)) hW₁ hc₁ hr₁'.2 hx₁ hc₃ hr₃'.2 hx₃ hβ₁ (hβ₁₂.trans (hβ₂.trans hcβb))
      (by exact hFe₁ ▸ hd₁) hJ μ ν x l hl (hx.trans (Finset.inter_subset_inter_right hA)) 0 le_rfl (fun h => absurd h (lt_irrefl _))
    have k₂ := Hb rfl (hmT heb) D₂ D' (heb.trans hF'.eM₁_le) ((by omega : Qb ≤ K.eM₁).trans hF'.eM₁_le) (hreb (by omega) heb) hF₂.two_mul_L_le h₂D
      (W₂.supportCollar hR2) (W'.mono (heM₁ := heb.trans h') heb (by omega)) hW₂ hc₂ hr₂''.2 hx₂ hc₃ hr₃'.2 hx₃ hβ₂0 (hβ₂.trans hcβb)
      (by exact hFe₂ ▸ hd₂) hJ μ ν x l hl (hx.trans (Finset.inter_subset_inter_right hA)) d hd
      (fun _ w hw i hi b' _ _ _ h => hf₂ i hi b' (by rw [hFe₂]; exact h) w (Finset.mem_inter.1 (hx hw)).1)
    rw [← hFe₁] at k₁
    rw [← hFe₂] at k₂
    have k₃ := mul_le_mul_of_nonneg_right (hsum hCb (le_max_right _ _) (min_le_right _ _)) (sq_nonneg (S.spacing 0 / S.spacing l))
    rw [add_mul] at k₃
    rw [abs_sub_comm] at k₁
    exact (abs_sub_le _ _ _).trans ((add_le_add k₁ k₂).trans k₃)

end MinimiserConstants

end WilsonLoop

end CoreLean

end
