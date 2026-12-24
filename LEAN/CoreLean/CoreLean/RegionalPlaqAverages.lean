module

public import CoreLean.RetainedRegionalRegularAverages

@[expose] public section

/-! # `prop:regular-averages`(ii) for the actual averages at an arbitrary plaquette

`RegionalAveragesAt` controls the canonical averages `M^l(U)` on the region `InR h nl μ μ` of a bond of the level
`nl` (its two blocks). The proposition of the core holds for an arbitrary plaquette `p'` of `T^{(j)}`: the blocks of
order `j` of its four corners, the region `InR h nl μ ν` (`regular_averages_ii`, general in `μ ≠ ν`). This module
repeats the chain `rg_of_bond`, `box_site`, `box_plaq`, `rg_sub`, `plaq_levels_active`,
`retained_regional_chart_agreement`, `retained_regional_regular_averages` for the region `InR h nl μ ν`; the proofs
are those of the two-block case, which use the region only through its box inequalities. It is needed for the
gauges of the pairs of blocks on the enlarged boxes (step 5 of the proof of `thm:unit-lattice`(i)), whose plaquettes
may have their corners in four blocks of order `n + 1`. -/

open Matrix NormedSpace Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedRegionalRegularAverages

open LatticePaths LatticeKappa BlockPaths RegularAverages RelativeAverage
  MultiscaleAverages LevelsBridge AxialStraightLattice BoxGeometry AverageHolo MeanTransports AxialReference
  StraightExtension

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "loga" => (fun W : GLN => LogM (W : Mat))

/-- The region of the level `l` of the plaquette `p_{μν}` of the level `nl` (the blocks of order `nl − l` of its
corners). -/
abbrev Rq (h nl : ℕ) (μ ν : Fin 4) (l : ℕ) (x : Fin 4 → ℤ) : Prop := RegularAverages.InR h nl μ ν l x

/-- The bonds with both ends in the blocks of the ends of a bond of the level `l + 1` lie in the region of the
level `l`. -/
lemma rq_of_bond {h nl l : ℕ} {μ ν ρ : Fin 4} {x : Fin 4 → ℤ} (h0 : Rq h nl μ ν (l + 1) x)
    (h1 : Rq h nl μ ν (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1)) {w : Fin 4 → ℤ}
    (hw : LatticePaths.InBox (loD h) (hiD h ρ ρ) w) : Rq h nl μ ν l (x + Lz h ^ l • w) := by
  set Q : ℤ := Lz h ^ l with hQ
  have hQ0 : 0 < Q := pow_pos (Lz_pos h) l
  have hpow : Lz h ^ (l + 1) = Q * (2 * h + 1) := by rw [pow_succ, hQ]; rfl
  have hstep : Hw h nl l = Hw h nl (l + 1) + Q * h := Hw_step
  intro σ
  have a0 := h0 σ
  have a1 := h1 σ
  have hwσ := hw σ
  simp only [loD, hiD, or_self] at hwσ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hpow] at a1 ⊢
  rw [hstep]
  have hlo : Q * (-(h : ℤ)) ≤ Q * w σ := mul_le_mul_of_nonneg_left hwσ.1 hQ0.le
  by_cases hs1 : σ = ρ
  · subst hs1
    simp only [↓reduceIte] at hwσ
    simp only [↓reduceIte, mul_one] at a1
    have hhi : Q * w σ ≤ Q * (3 * h + 1) := mul_le_mul_of_nonneg_left hwσ.2 hQ0.le
    by_cases hm : w σ ≤ h
    · have : Q * w σ ≤ Q * h := mul_le_mul_of_nonneg_left hm hQ0.le
      constructor <;> nlinarith
    · push Not at hm
      have : Q * ((h : ℤ) + 1) ≤ Q * w σ := mul_le_mul_of_nonneg_left (by omega) hQ0.le
      constructor <;> nlinarith
  · simp only [hs1, ↓reduceIte] at hwσ
    have hhi : Q * w σ ≤ Q * h := mul_le_mul_of_nonneg_left hwσ.2 hQ0.le
    constructor <;> nlinarith

/-- A site of the blocks of a bond of the level `l + 1` is the image of a point of the region of the level `l`. -/
lemma rq_box_site {n : ℕ} [NeZero n] {h nl l : ℕ} (hn : 4 * h + 4 ≤ n) {μ ν ρ : Fin 4} (y : Site n)
    {x : Fin 4 → ℤ} (hx : Lat (Lz h) (l + 1) x) (h0 : Rq h nl μ ν (l + 1) x)
    (h1 : Rq h nl μ ν (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1)) {κ : Fin 4} {z : Site n}
    (hb : BoxBond (img h y l x) h ρ κ z) :
    ∃ x', Lat (Lz h) l x' ∧ Rq h nl μ ν l x' ∧ Rq h nl μ ν l (x' + Lz h ^ l • Pi.single κ 1) ∧
      z = img h y l x' := by
  obtain ⟨hm, hm'⟩ := box_bond hn hb
  set m := rep (img h y l x) h z
  have hxl := CoreLean.AxialStraightLattice.lat_le hx
  refine ⟨x + Lz h ^ l • m, lat_add_smul hxl m, rq_of_bond h0 h1 hm, ?_, ?_⟩
  · have e : x + Lz h ^ l • m + Lz h ^ l • Pi.single κ 1 = x + Lz h ^ l • (m + Pi.single κ 1) := by
      rw [smul_add, add_assoc]
    rw [e]; exact rq_of_bond h0 h1 hm'
  · rw [← img_add y hxl, StraightExtension.ofs_rep]

/-- The plaquettes of the box of the average at a bond of the level `l + 1` have their corners in the region of the
level `l`. -/
lemma rq_box_plaq {n : ℕ} [NeZero n] {h nl l : ℕ} (hn : 4 * h + 4 ≤ n) {μ ν ρ : Fin 4} (y : Site n)
    {x : Fin 4 → ℤ} (hx : Lat (Lz h) (l + 1) x) (h0 : Rq h nl μ ν (l + 1) x)
    (h1 : Rq h nl μ ν (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1)) {μ' ν' : Fin 4} {z : Site n}
    (hz : PlaqIn (boxR (img h y l x) (loD h) (hiD h ρ ρ)) μ' ν' z) :
    ∃ x', Lat (Lz h) l x' ∧ Rq h nl μ ν l x' ∧ Rq h nl μ ν l (x' + Lz h ^ l • Pi.single μ' 1) ∧
      Rq h nl μ ν l (x' + Lz h ^ l • Pi.single ν' 1) ∧ z = img h y l x' := by
  obtain ⟨m, hm, hm1, hm2, -, rfl⟩ := plaqIn_box hn (img h y l x) ρ ρ μ' ν' z hz
  have hxl := CoreLean.AxialStraightLattice.lat_le hx
  have e : ∀ w : Fin 4 → ℤ, x + Lz h ^ l • m + Lz h ^ l • w = x + Lz h ^ l • (m + w) := fun w => by
    rw [smul_add, add_assoc]
  refine ⟨x + Lz h ^ l • m, lat_add_smul hxl m, rq_of_bond h0 h1 hm, ?_, ?_, ?_⟩
  · rw [e]; exact rq_of_bond h0 h1 hm1
  · rw [e]; exact rq_of_bond h0 h1 hm2
  · rw [img_add y hxl]

/-- The region of the level `m` of the sub-hierarchy of a plaquette of the level `l` with corners in the region lies
in the region of the level `m`. -/
lemma rq_sub {h nl l m : ℕ} {μ ν μ' ν' : Fin 4} (hlm : m ≤ l) (hl : l ≤ nl) {x x' : Fin 4 → ℤ}
    (h0 : Rq h nl μ ν l x) (h1 : Rq h nl μ ν l (x + Lz h ^ l • Pi.single μ' 1))
    (h2 : Rq h nl μ ν l (x + Lz h ^ l • Pi.single ν' 1)) (hx' : RegularAverages.InR h l μ' ν' m x') :
    Rq h nl μ ν m (x + x') := by
  have hadd := Hw_add h nl l m
  intro σ
  have a0 := h0 σ
  have b := hx' σ
  simp only [Pi.add_apply]
  rw [hadd]
  by_cases hσ : σ = μ' ∨ σ = ν'
  · simp only [hσ, ↓reduceIte] at b
    have hc : x σ + Lz h ^ l ≤ (if σ = μ ∨ σ = ν then Lz h ^ nl else 0) + Hw h nl l := by
      rcases hσ with rfl | rfl
      · have := (h1 σ).2
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] using this
      · have := (h2 σ).2
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] using this
    constructor <;> linarith [a0.1, b.1, b.2]
  · simp only [hσ, ↓reduceIte, zero_add] at b
    constructor <;> linarith [a0.1, a0.2, b.1, b.2]

/-- **The plaquettes of the levels** on the region of a plaquette (`plaq_levels_active` for `InR h nl μ ν`). -/
theorem plaq_levels_active_q (G : GaugeGroup N) (hG : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ (h : ℕ), 1 ≤ h → ∀ (nl : ℕ) (μ ν : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, l < nl → 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U : ∀ l, Config N (nn l)),
      (∀ l, l ≤ nl → IsGField G (U l)) →
      ∀ {ι : Type} [Fintype ι] {P : ι → Type} [∀ x, Fintype (P x)] (off : ι → Fin 4 → ℤ)
        (ord : ∀ x, P x → List (Fin 4)), 0 < Fintype.card ι → (∀ x, 0 < Fintype.card (P x)) →
      (∀ x, AxialReference.InM h (off x)) → (∀ x Γ, (ord x Γ).Perm [0, 1, 2, 3]) →
      ∀ α : ℝ, 0 ≤ α → α ≤ c₂ →
      (∀ μ' ν' x, Lat (Lz h) 0 x → Rq h nl μ ν 0 x → Rq h nl μ ν 0 (x + Pi.single μ' 1) →
        Rq h nl μ ν 0 (x + Pi.single ν' 1) → Rq h nl μ ν 0 (x + Pi.single μ' 1 + Pi.single ν' 1) →
        hs (((plaq (U 0) μ' ν' (img h (base 0) 0 x) : GLN) : Mat) - 1) ≤
          α * ((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ nl) →
      ∀ l, l ≤ nl →
      (∀ m, m < l → ∀ (ρ : Fin 4) (x : Fin 4 → ℤ), Lat (Lz h) (m + 1) x → Rq h nl μ ν (m + 1) x →
        Rq h nl μ ν (m + 1) (x + Lz h ^ (m + 1) • Pi.single ρ 1) →
        U (m + 1) ρ (img h (base (m + 1)) (m + 1) x) = avgB G (U m) (img h (base m) m x) ρ (2 * h + 1) off ord) →
      ∀ μ' ν', μ' ≠ ν' → ∀ x, Lat (Lz h) l x → Rq h nl μ ν l x →
        Rq h nl μ ν l (x + Lz h ^ l • Pi.single μ' 1) → Rq h nl μ ν l (x + Lz h ^ l • Pi.single ν' 1) →
        hs (((plaq (U l) μ' ν' (img h (base l) l x) : GLN) : Mat) - 1) ≤
          2 * (α * ((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ (nl - l)) := by
  obtain ⟨c₂, hc₂, hRA⟩ := regular_averages_ii G hG hN
  refine ⟨c₂, hc₂, ?_⟩
  intro h hh nl μ ν nn _ hn base U hU ι _ P _ off ord hι hP hoff hord α hα hαc hbase l hl hrel μ' ν' hμν x hx
    r0 r1 r2
  set K : ℝ := (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹ with hK
  have hK0 : 0 ≤ K := by positivity
  have hK1 : K ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by push_cast; linarith))
  set α' := α * K ^ (nl - l) with hα'
  have hα'0 : 0 ≤ α' := by positivity
  have hα'c : α' ≤ c₂ := (mul_le_of_le_one_right hα (pow_le_one₀ hK0 hK1)).trans hαc
  have hxm : ∀ m, m ≤ l → Lat (Lz h) m x := fun m hm σ => (pow_dvd_pow (Lz h) hm).trans (hx σ)
  set base' : ∀ m, Site (nn m) := fun m => img h (base m) m x with hbase'
  have key := hRA h hh l μ' ν' hμν nn (fun m hm => hn m (hm.trans_le hl)) base' U (fun m hm => hU m (hm.trans hl))
    off ord hι hP hoff hord ?_ α' hα'0 hα'c ?_
  · exact key.1.trans key.2
  · intro m hm ρ x' hx' q0 q1
    have hm1 : m + 1 ≤ l := hm
    simp only [hbase']
    rw [CoreLean.AxialRegular.img_img (base (m + 1)) (hxm (m + 1) hm1) hx', CoreLean.AxialRegular.img_img (base m) (hxm m (by omega)) (CoreLean.AxialStraightLattice.lat_le hx')]
    have e : x + (x' + Lz h ^ (m + 1) • Pi.single ρ 1) = x + x' + Lz h ^ (m + 1) • Pi.single ρ 1 := by
      rw [add_assoc]
    refine hrel m (by omega) ρ (x + x') ?_ (rq_sub hm1 hl r0 r1 r2 q0) ?_
    · exact fun σ => dvd_add (hxm (m + 1) hm1 σ) (hx' σ)
    · rw [← e]; exact rq_sub hm1 hl r0 r1 r2 q1
  · intro μ'' ν'' x' ⟨hx', q0, q1, q2, q3⟩
    simp only [hbase']
    rw [CoreLean.AxialRegular.img_img (base 0) (hxm 0 (Nat.zero_le _)) hx']
    have hb := hbase μ'' ν'' (x + x') (fun σ => dvd_add (hxm 0 (Nat.zero_le _) σ) (hx' σ))
      (rq_sub (Nat.zero_le _) hl r0 r1 r2 q0)
      (by have := rq_sub (Nat.zero_le _) hl r0 r1 r2 q1; simpa [add_assoc] using this)
      (by have := rq_sub (Nat.zero_le _) hl r0 r1 r2 q2; simpa [add_assoc] using this)
      (by have := rq_sub (Nat.zero_le _) hl r0 r1 r2 q3; simpa [add_assoc] using this)
    refine hb.trans (le_of_eq ?_)
    rw [hα', mul_assoc, ← pow_add, Nat.sub_add_cancel hl]

/-- **Local realness and plaquette control of the canonical averages on the region of a plaquette**
(`RegionalAveragesAt` for `InR h nl μ ν`). -/
def RegionalPlaqAveragesAt (G : GaugeGroup N) (h : ℕ) (ε : ℝ) : Prop :=
  ∀ (m k nl : ℕ) (μ ν : Fin 4), nl ≤ k → (∀ l < nl, 4 * h + 4 ≤ nn h m k l) →
    ∀ (c : Fin 4 → ℤ) (U : Config N (nn h m k 0)) (α : ℝ), IsGField G U →
    0 ≤ α → α ≤ ε →
    let base := baseOf h m k c nl
    let V := Mpow h m k (fun _ => True) loga U
    let K : ℝ := (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹
    (∀ ν' κ x, Lat (Lz h) 0 x → Rq h nl μ ν 0 x → Rq h nl μ ν 0 (x + Pi.single ν' 1) →
      Rq h nl μ ν 0 (x + Pi.single κ 1) → Rq h nl μ ν 0 (x + Pi.single ν' 1 + Pi.single κ 1) →
      hs (((plaq U ν' κ (img h (base 0) 0 x) : GLN) : Mat) - 1) ≤ α * K ^ nl) →
    ∀ l ≤ nl,
      (∀ ν' x, Lat (Lz h) l x → Rq h nl μ ν l x → Rq h nl μ ν l (x + Lz h ^ l • Pi.single ν' 1) →
        V l ν' (img h (base l) l x) ∈ G.carrier) ∧
      (∀ ν' κ x, Lat (Lz h) l x → Rq h nl μ ν l x →
        Rq h nl μ ν l (x + Lz h ^ l • Pi.single ν' 1) →
        Rq h nl μ ν l (x + Lz h ^ l • Pi.single κ 1) →
        Rq h nl μ ν l (x + Lz h ^ l • Pi.single ν' 1 + Lz h ^ l • Pi.single κ 1) →
        hs (((plaq (V l) ν' κ (img h (base l) l x) : GLN) : Mat) - 1) ≤ 2 * α * K ^ (nl - l))

-- The proof of `retained_regional_chart_agreement` and `retained_regional_regular_averages` for `InR h nl μ ν`.
theorem retained_regional_plaq_averages [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ RegionalPlaqAveragesAt G h ε := by
  classical
  obtain ⟨c₂, hc₂, hPL⟩ := plaq_levels_active_q G hG (NeZero.pos N)
  choose ce hce heq using fun ν : Fin 4 => avgM_eq_avgB G hG h ν
  let cem := Finset.univ.inf' Finset.univ_nonempty ce
  have hcem : 0 < cem := (Finset.lt_inf'_iff _).2 fun ν _ => hce ν
  let ε := min c₂ (cem / 2)
  refine ⟨ε, lt_min hc₂ (by positivity), ?_⟩
  intro m k nl μ ν₀ hnl hSize c U α hU hα hαε
  dsimp only
  intro hBase l hl
  let V := Mpow h m k (fun _ => True) loga U
  let W := chartLevels G h m k U
  let base := baseOf h m k c nl
  let K : ℝ := (((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹
  have hK₀ : 0 ≤ K := by positivity
  have hK₁ : K ≤ 1 := by
    have hL : (1 : ℝ) ≤ ((2 * h + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL)
  have h2α : 2 * α ≤ cem := by
    have h := hαε.trans (min_le_right c₂ (cem / 2))
    linarith only [h]
  have hChartRel (j : ℕ) (hj : j < nl) (ν : Fin 4) (x : Fin 4 → ℤ)
      (hx : Lat (Lz h) (j + 1) x) :
      W (j + 1) ν (img h (base (j + 1)) (j + 1) x) =
        avgB G (W j) (img h (base j) j x) ν (2 * h + 1) (offP h) (ordG h) := by
    change avgB G (W j) (up h m k j (img h (base (j + 1)) (j + 1) x))
      ν (2 * h + 1) (offP h) (ordG h) = _
    rw [up_img h m k base j (hj.trans_le hnl)
      (base_up h m k c nl j hj (hj.trans_le hnl)) x hx]
  have hChartPlaq (j : ℕ) (hj : j ≤ nl) (ν κ : Fin 4) (x : Fin 4 → ℤ)
      (hx : Lat (Lz h) j x) (r₀ : Rq h nl μ ν₀ j x)
      (r₁ : Rq h nl μ ν₀ j (x + Lz h ^ j • Pi.single ν 1))
      (r₂ : Rq h nl μ ν₀ j (x + Lz h ^ j • Pi.single κ 1)) :
      hs (((plaq (W j) ν κ (img h (base j) j x) : GLN) : Mat) - 1) ≤ 2 * α * K ^ (nl - j) := by
    by_cases hνκ : ν = κ
    · subst κ
      rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      positivity
    have H := hPL h hh nl μ ν₀ (nn h m k) hSize base W (fun i _ => chartLevels_real hG h m k U hU i)
      (offP h) (ordG h) (by simp [Pts]) (fun p => card_ords_pos _)
      (offP_inM h) (ordG_perm h) α hα (hαε.trans (min_le_left _ _)) hBase j hj
      (fun i hi d y hy _ _ => hChartRel i (hi.trans_le hj) d y hy) ν κ hνκ x hx r₀ r₁ r₂
    simpa only [K, mul_assoc] using H
  have hAgree : ∀ j ≤ nl, ∀ ν x, Lat (Lz h) j x → Rq h nl μ ν₀ j x →
      Rq h nl μ ν₀ j (x + Lz h ^ j • Pi.single ν 1) →
      V j ν (img h (base j) j x) = W j ν (img h (base j) j x) := by
    intro j
    induction j with
    | zero =>
      intro _ ν x _ _ _
      rfl
    | succ j ih =>
      intro hj ν x hx r₀ r₁
      have hj' : j < nl := hj
      have hDim := hSize j hj'
      have hEq : avgM (V j) (img h (base j) j x) ν h =
          avgM (W j) (img h (base j) j x) ν h := by
        apply avgM_local (by omega : 4 * h + 2 ≤ nn h m k j)
        intro κ z hz hz'
        obtain ⟨x', hx', s₀, s₁, rfl⟩ := rq_box_site hDim (base j) hx r₀ r₁
          (show BoxBond (img h (base j) j x) h ν κ z from ⟨hz, hz'⟩)
        exact ih (Nat.le_of_lt hj') κ x' hx' s₀ s₁
      have hαj : 2 * α * K ^ (nl - j) ≤ ce ν :=
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hK₀ hK₁)).trans
          (h2α.trans (Finset.inf'_le _ (Finset.mem_univ ν)))
      have hCanon : avgM (W j) (img h (base j) j x) ν h =
          avgB G (W j) (img h (base j) j x) ν (2 * h + 1) (offP h) (ordG h) := by
        apply heq ν (W j) (chartLevels_real hG h m k U hU j) hDim
          (img h (base j) j x) (2 * α * K ^ (nl - j)) (by positivity) hαj
        intro d e z hz
        obtain ⟨x', hx', s₀, s₁, s₂, rfl⟩ := rq_box_plaq hDim (base j) hx r₀ r₁ hz
        exact hChartPlaq j (Nat.le_of_lt hj') d e x' hx' s₀ s₁ s₂
      exact (mpow_level h m k U c nl j hj' (hj'.trans_le hnl) ν x hx).trans
        (hEq.trans (hCanon.trans (hChartRel j hj' ν x hx).symm))
  constructor
  · intro ν x hx r₀ r₁
    change V l ν (img h (base l) l x) ∈ G.carrier
    rw [hAgree l hl ν x hx r₀ r₁]
    exact chartLevels_real hG h m k U hU l ν _
  · intro ν κ x hx r₀ r₁ r₂ r₃
    change hs (((plaq (V l) ν κ (img h (base l) l x) : GLN) : Mat) - 1) ≤ 2 * α * K ^ (nl - l)
    let ev (d : Fin 4) : Fin 4 → ℤ := Lz h ^ l • Pi.single d 1
    have hShift (d : Fin 4) : img h (base l) l (x + ev d) = img h (base l) l x + unit _ d := by
      exact (img_unit (base l) hx d).symm
    have hLat (d : Fin 4) : Lat (Lz h) l (x + ev d) := lat_add_smul hx _
    have r₄ : Rq h nl μ ν₀ l (x + ev κ + ev ν) := by
      rw [add_right_comm]; exact r₃
    have hP : plaq (V l) ν κ (img h (base l) l x) =
        plaq (W l) ν κ (img h (base l) l x) := by
      rw [plaq_eq, plaq_eq, ← hShift ν, ← hShift κ,
        hAgree l hl ν x hx r₀ r₁, hAgree l hl κ (x + ev ν) (hLat ν) r₁ r₃,
        hAgree l hl ν (x + ev κ) (hLat κ) r₂ r₄, hAgree l hl κ x hx r₀ r₂]
    rw [hP]
    exact hChartPlaq l hl ν κ x hx r₀ r₁ r₂

end CoreLean.RetainedRegionalRegularAverages
