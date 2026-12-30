module

public import CoreLean.WilsonLoop.Core.PieceLinking
public import CoreLean.WilsonLoop.Core.OpenClasses
public import CoreLean.WilsonLoop.Core.CollectionDepths
public import CoreLean.WilsonLoop.Core.Density
public import CoreLean.WilsonLoop.Core.BoundarySupport
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.Schwarz

/-!
# Pieces of a relic term of a kept region

Core, `lem:kept-pieces`, `eq:kept-pieces`. The interpolation is read in a family of
the old relic term. Only its restriction to the open disc is differentiated. For radius
one the bound at the endpoint comes directly from variation along the family.
-/

@[expose] public section

open Finset Metric Function
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.ParamExp

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {N : Finset ι} {k : ℕ}
  {σ : Fin k → Finset ι} {f g : (Fin k → ι → ℂ) → ℂ} {r : ℝ}

/-- Linearity of successive expansions on the polydisc. At intermediate stages only
the values on the remaining polydisc need agree. -/
theorem stagesCoeff_sub (hr : 1 < r) (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (hg : AnalyticOnNhd ℂ g (ball 0 r)) :
    stagesCoeff N σ (f - g) = stagesCoeff N σ f - stagesCoeff N σ g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stagesCoeff_succ, stagesCoeff_succ σ f, stagesCoeff_succ σ g,
      ← ih (analyticOnNhd_firstStage hr hf) (analyticOnNhd_firstStage hr hg)]
    refine stagesCoeff_congr hr (analyticOnNhd_firstStage hr (hf.sub hg))
      ((analyticOnNhd_firstStage hr hf).sub (analyticOnNhd_firstStage hr hg)) fun t ht ↦ ?_
    have ht' := admissibleParams_subset_ball (one_pos.trans hr) ht
    exact coeff_sub
      ((analyticOnNhd_comp_piecewise_ball (N := N) (analyticOnNhd_comp_cons_right hf ht')
        (one_mem_ball hr)).mono (unitBox_zero_subset_ball hr))
      ((analyticOnNhd_comp_piecewise_ball (N := N) (analyticOnNhd_comp_cons_right hg ht')
        (one_mem_ball hr)).mono (unitBox_zero_subset_ball hr))

/-- A nonempty triple annihilates the value on the plain chain. -/
theorem stagesCoeff_sub_const (hr : 1 < r) (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (c : ℂ) (hne : ∃ j, (σ j).Nonempty) :
    stagesCoeff N σ (fun s ↦ f s - c) = stagesCoeff N σ f := by
  obtain ⟨j, x, hx⟩ := hne
  have hz : stagesCoeff N σ (fun _ ↦ c) = 0 :=
    stagesCoeff_eq_zero (ρ := fun _ ↦ ∅) hr analyticOnNhd_const j
      (fun _ _ _ _ _ _ _ ↦ rfl) fun _ _ h ↦ notMem_empty x (h hx)
  exact (stagesCoeff_sub (N := N) (σ := σ) (g := fun _ ↦ c) hr hf analyticOnNhd_const).trans
    (by rw [hz, sub_zero])

end CoreLean.ParamExp

namespace CoreLean.WilsonLoop

open ParamExp Cubes

namespace BoundaryFamily

variable {N n j : ℕ} [NeZero n] {π : CubeGrid n} {P : Type*}
  {T : BoundaryFamily N π j P} {B : Finset π.Idx}
  {𝒜 : Set (PolydiscFamily (BdArgs N n j (T.support B)))} {b Z : ℝ}

/-- Schwarz's lemma along the move from the plain pair. The path in parameter space
is allowed to be a line in a larger family containing the real point. -/
theorem VariesBy.keptDisc (hv : T.VariesBy B 𝒜 b) (hZ : 1 ≤ Z)
    {F : ScaleForms N n} {p : P} {φ : PolydiscFamily (BdArgs N n j (T.support B))}
    (hm : φ ∈ 𝒜) (hh : φ.IsHolomorphic (T.tripleEmbedding B))
    (hd : Set.MapsTo φ.toFun φ.domain (T.domain B F p))
    (hol : DifferentiableOn ℂ (fun x ↦ T B (φ.toFun x).1 F p (φ.toFun x).2.1
      (φ.toFun x).2.2) φ.domain)
    {l : ℂ → Fin φ.dim → ℂ} (hl : DifferentiableOn ℂ l (ball 0 Z))
    (hlm : Set.MapsTo l (ball 0 Z) φ.domain) (he : l 1 ∈ φ.domain) :
    let V := fun z ↦ T B (φ.toFun (l z)).1 F p (φ.toFun (l z)).2.1 (φ.toFun (l z)).2.2
    ‖V 1 - V 0‖ ≤ b / Z := by
  intro V
  have hm₀ := hlm (mem_ball_self (zero_lt_one.trans_le hZ))
  have hb := hv F p φ hm hh hd
  have hh' : DifferentiableOn ℂ V (ball 0 Z) := hol.comp hl hlm
  have h1 : (1 : ℂ) ∈ closedBall 0 Z := by simpa [mem_closedBall_zero_iff]
  simpa using Complex.norm_sub_le_div_mul_norm_sub_of_mapsTo_ball_of_mem_closedBall hh'
    (fun z hz ↦ hb _ (hlm hz) _ hm₀) h1 (hb _ he _ hm₀)

/-- A move on the kept region for each member of the polydisc of outer and inner
parameters. The endpoints are the two readings of the relic term. -/
def KeptDisc (T : BoundaryFamily N π j P) (B : Finset π.Idx)
    (𝒜 : Set (PolydiscFamily (BdArgs N n j (T.support B)))) (F : ScaleForms N n)
    (p : P) (Z : ℝ) (plain value : ℂ) : Prop :=
  ∃ φ ∈ 𝒜, φ.IsHolomorphic (T.tripleEmbedding B) ∧
    Set.MapsTo φ.toFun φ.domain (T.domain B F p) ∧
    let V := fun x ↦ T B (φ.toFun x).1 F p (φ.toFun x).2.1 (φ.toFun x).2.2
    DifferentiableOn ℂ V φ.domain ∧ ∃ l : ℂ → Fin φ.dim → ℂ,
      DifferentiableOn ℂ l (ball 0 Z) ∧ Set.MapsTo l (ball 0 Z) φ.domain ∧
      l 1 ∈ φ.domain ∧ V (l 0) = plain ∧ V (l 1) = value

/-- **The analytic estimate of `lem:kept-pieces`**. The radius is
`c ρ₀,n exp(δ d_S / 2) / K`. No absolute bound of the relic term is used. -/
theorem VariesBy.norm_keptPiece_le {g : CubeGrid n} {κ : Type*} [Fintype κ]
    {X J : κ → Finset g.Idx} {σ : ℕ → Finset g.Idx}
    {f : (Fin 3 → g.Idx → ℂ) → ℂ} {plain : ℂ} {κ₁ K c ρ δ d : ℝ}
    {F : ScaleForms N n} {p : P}
    (hv : T.VariesBy B 𝒜 b) (hκ : 1 ≤ κ₁) (hK : 0 < K)
    (hZ : K * Real.exp (-(δ * d / 2)) ≤ c * ρ)
    (hne : ∃ j : Fin 3, (σ j).Nonempty)
    (hf : AnalyticOnNhd ℂ f (ball 0 (Real.exp κ₁)))
    (hm : ∀ s ∈ admissibleParams (innerCubes X) (fun j : Fin 3 ↦ σ j) (Real.exp κ₁),
      T.KeptDisc B 𝒜 F p (c * ρ * Real.exp (δ * d / 2) / K) plain (f s))
    (hdep : ∀ j : Fin 3, ∀ s ∈ admissibleParams (innerCubes X)
      (fun j : Fin 3 ↦ σ j) (Real.exp κ₁), DependsOnReached
        (fun S ↦ (wallGraph (ZMod g.num)).touchingPart S (besideSources J))
        (σ j ∪ innerCubes X) (Real.exp κ₁) fun t ↦ f (update s j t)) :
    ‖stagesCoeff (innerCubes X) (fun j : Fin 3 ↦ σ j) f‖ ≤
      K * (b / (c * ρ)) * Real.exp (-(δ * d / 2)) *
        Real.exp (-(κ₁ - 1) * CubeGrid.pieceCount (g := g) X J σ 3) := by
  have hZ' : 1 ≤ c * ρ * Real.exp (δ * d / 2) / K := by
    rw [Real.exp_neg, ← div_eq_mul_inv] at hZ
    rw [le_div_iff₀ hK, one_mul]
    exact (div_le_iff₀ (Real.exp_pos _)).1 hZ
  have hr := Real.one_lt_exp_iff.2 (zero_lt_one.trans_le hκ)
  rw [← stagesCoeff_sub_const hr hf plain hne, CubeGrid.pieceCount, ← Fin.sum_univ_eq_sum_range]
  refine norm_stagesCoeff_le_exp_joinNumber (A := fun _ ↦ besideSources J) hκ
    (hf.sub analyticOnNhd_const) ?_ ?_
  · intro s hs
    obtain ⟨φ, hφ, hh, hd, hol, l, hl, hlm, he, h0, h1⟩ := hm s hs
    have hb := hv.keptDisc hZ' hφ hh hd hol hl hlm he
    dsimp only at hb h0 h1
    rw [h0, h1] at hb
    refine hb.trans_eq ?_
    rw [Real.exp_neg]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  · intro j s hs U hu x hx hx'
    exact congrArg (· - plain) (hdep j s hs U hu x hx hx')

end BoundaryFamily

section Ages

open Real

variable {s : StepNumbers} {D : ThresholdData} {C : CubeSystem} {m n : ℕ}

/-- The power of the logarithm in `eq:kept-pieces-age`, before using decay in age. -/
theorem StepNumbers.IsAdmissible.kept_relicCount (h : s.IsAdmissible D C)
    (hm : m ≤ C.k) (hγ : 1 ≤ logInv D.γ) :
    relicCount C s.ĝ m ≤ 2 * PolymerGrid.D7 * (104 * (C.L : ℝ)) ^ 4 *
      logInv (s.ĝ m) ^ (5 * D.r) := by
  let x := logInv (s.ĝ m)
  have hx : 1 ≤ x := hγ.trans (h.logInv_ge hm)
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hr := D.two_le_r
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast (show 1 ≤ C.L by have := C.three_le_L; omega)
  have hR : (C.R m : ℝ) ≤ (C.L : ℝ) * x ^ D.r := by
    rw [show C.R m = C.L ^ C.eR m from rfl, Nat.cast_pow]
    cases he : C.eR m with
    | zero =>
      rw [pow_zero]
      exact one_le_mul_of_one_le_of_one_le hL (Real.one_le_rpow hx (by linarith))
    | succ e =>
      rw [pow_succ', mul_le_mul_iff_right₀ (zero_lt_one.trans_le hL)]
      by_contra! hc
      have hh := (h.R_least m hm).2 hc.le
      omega
  have hD := PolymerGrid.D7_pos
  have hx2 : x ^ 2 ≤ x ^ D.r := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hx hr
  have he : Real.log ((s.ĝ m ^ 2)⁻¹) = x := by simp only [x, logInv, inv_pow]
  unfold relicCount
  rw [he]
  calc
    _ ≤ 2 * PolymerGrid.D7 * (104 * ((C.L : ℝ) * x ^ D.r)) ^ 4 * x ^ D.r := by gcongr
    _ = _ := by
      rw [show 5 * D.r = D.r * (4 : ℕ) + D.r by push_cast; ring,
        Real.rpow_add (zero_lt_one.trans_le hx), Real.rpow_mul hx₀, Real.rpow_natCast]
      ring

/-- Uniform control of the age dependence for small `γ`. -/
theorem StepNumbers.IsAdmissible.kept_age (h : s.IsAdmissible D C)
    (hm : m < n) (hn : n ≤ C.k) (hγ : 10 * D.r ≤ logInv D.γ) :
    relicCount C s.ĝ m ≤ 2 * PolymerGrid.D7 * (104 * (C.L : ℝ)) ^ 4 *
      logInv (s.ĝ n) ^ (5 * D.r) * exp (n - m : ℝ) := by
  have hr := D.two_le_r
  have hγ' : 1 ≤ logInv D.γ := by linarith
  let x := logInv (s.ĝ n)
  let d : ℝ := n - (m : ℝ)
  have hd : 0 < d := sub_pos.2 (by exact_mod_cast hm)
  have hx : 10 * D.r ≤ x := hγ.trans (h.logInv_ge hn)
  have hx₀ : 0 < x := by linarith
  have hle : logInv (s.ĝ m) ≤ x * exp (2 * d / x) := by
    have hlog : log (2 * d) ≤ 2 * d - 1 := log_le_sub_one_of_pos (by positivity)
    refine (h.logInv_le_add_log hm hn).trans ?_
    change x + log (2 * d) ≤ _
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (2 * d / x)) hx₀.le
    rw [mul_add, mul_div_cancel₀ _ hx₀.ne'] at he
    linarith only [hlog, he]
  have hD := PolymerGrid.D7_pos
  refine (h.kept_relicCount (hm.le.trans hn) hγ').trans ?_
  rw [mul_assoc (2 * PolymerGrid.D7 * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hm₀ := zero_le_one.trans (hγ'.trans (h.logInv_ge (hm.le.trans hn)))
  refine (Real.rpow_le_rpow hm₀ hle (by linarith : 0 ≤ 5 * D.r)).trans ?_
  rw [Real.mul_rpow hx₀.le (exp_pos _).le, ← Real.exp_mul]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (Real.rpow_nonneg hx₀.le _)
  change 2 * d / x * (5 * D.r) ≤ d
  rw [div_mul_eq_mul_div, div_le_iff₀ hx₀]
  linarith only [mul_le_mul_of_nonneg_left hx hd.le]

/-- The two distance estimates pay for one spatial exponential and the number of
possible marks of a given age in a cube (Core, `eq:kept-pieces-age`). -/
theorem kept_age_decay {a L δ M R d : ℝ} (ha : 0 ≤ a) (hL : 1 ≤ L)
    (hδ : 0 ≤ δ) (h₁ : R * M ≤ d) (h₂ : 27 * M * (a - 2) ≤ d)
    (hr : 4 * log L + 1 ≤ 27 / 8 * δ * M) :
    exp (4 * log L * a) * exp a * exp (-(δ * d / 2)) ≤
      exp (27 / 2 * δ * M) * exp (-(δ * R * M / 4)) * exp (-a) := by
  rw [← exp_add, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h₁ hδ, mul_le_mul_of_nonneg_left h₂ hδ,
    mul_le_mul_of_nonneg_right hr ha, mul_nonneg (Real.log_nonneg hL) ha]


/-- Disjoint relic regions of one scale have distinct marked cubes. Thus at most
`L^(4(n-m))` of their marks can lie in a prescribed cube of the current scale. -/
theorem Label.card_kept_marks_le {ℓ : Label C n} (hm : m ≤ n)
    (I : Finset (Finset (Site C.size))) (mark : Finset (Site C.size) → (C.pi m
      (hm.trans ℓ.ord_le)).Idx) (b : (C.pi n ℓ.ord_le).Idx)
    (hI : ∀ X ∈ I, (m, X) ∈ ℓ.relics ∧ C.IsMarkedCube m (hm.trans ℓ.ord_le) X (mark X) ∧
      CubeGrid.parent (C.pi m (hm.trans ℓ.ord_le)) (C.pi n ℓ.ord_le) (mark X) = b) :
    #I ≤ (C.L ^ (n - m)) ^ 4 := by
  let g := C.pi m (hm.trans ℓ.ord_le)
  have hinj : Set.InjOn mark ↑I := by
    intro X hX Y hY he
    by_contra hn
    have hne : (m, X) ≠ (m, Y) := fun h ↦ hn (congrArg Prod.snd h)
    have hdis := ℓ.relic_disjoint _ (hI X hX).1 _ (hI Y hY).1 hne
    have hx : g.sites (mark X) ⊆ X := CubeGrid.mem_inner.1 (hI X hX).2.1.1
    have hy : g.sites (mark Y) ⊆ Y := CubeGrid.mem_inner.1 (hI Y hY).2.1.1
    rw [he] at hx
    exact disjoint_left.1 hdis (hx (g.centre_mem_sites _)) (hy (g.centre_mem_sites _))
  have hsub : I.image mark ⊆ CubeGrid.refine g (C.pi n ℓ.ord_le) {b} := by
    intro c hc
    obtain ⟨X, hx, rfl⟩ := mem_image.1 hc
    exact CubeGrid.mem_refine.2 (mem_singleton.2 (hI X hx).2.2)
  rw [← card_image_of_injOn hinj]
  refine (card_le_card hsub).trans_eq ?_
  rw [CubeGrid.card_refine (C.pi_side_dvd_pi_of_le hm ℓ.ord_le), card_singleton, one_mul,
    C.pi_side_div hm]

/-- Sum the region factors over the ages. The sets `I m` consist of the regions
whose marked cubes lie over the chosen current cube. The two lower bounds on `d`
are the distance bounds of `eq:kept-pieces-age`. -/
theorem StepNumbers.IsAdmissible.sum_kept_age_le (h : s.IsAdmissible D C)
    (hn : n ≤ C.k) (hγ : 10 * D.r ≤ logInv D.γ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hr : 4 * log C.L + 1 ≤ 27 / 8 * δ * C.M)
    {ι : Type*} (I : ℕ → Finset ι) (d : ℕ → ι → ℝ)
    (hI : ∀ m < n, #(I m) ≤ (C.L ^ (n - m)) ^ 4)
    (hd : ∀ m < n, ∀ i ∈ I m, (C.R n : ℝ) * C.M ≤ d m i ∧
      27 * C.M * ((n : ℝ) - m - 2) ≤ d m i) :
    ∑ m ∈ range n, ∑ i ∈ I m, relicCount C s.ĝ m * exp (-(δ * d m i / 2)) ≤
      2 * (2 * PolymerGrid.D7 * (104 * (C.L : ℝ)) ^ 4 * logInv (s.ĝ n) ^ (5 * D.r) *
        exp (27 / 2 * δ * C.M) * exp (-(δ * C.R n * C.M / 4))) := by
  let W := 2 * PolymerGrid.D7 * (104 * (C.L : ℝ)) ^ 4 * logInv (s.ĝ n) ^ (5 * D.r)
  have hD := PolymerGrid.D7_pos
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast (show 1 ≤ C.L by have := C.three_le_L; omega)
  have hx : 0 ≤ logInv (s.ĝ n) :=
    le_trans (by linarith only [D.two_le_r, hγ] : 0 ≤ logInv D.γ) (h.logInv_ge hn)
  have hw : 0 ≤ W := by unfold W; positivity
  let K := W * exp (27 / 2 * δ * C.M) * exp (-(δ * C.R n * C.M / 4))
  have hk : 0 ≤ K := by unfold K; positivity
  refine le_trans (b := ∑ a ∈ range (n + 1), (1 / (2 : ℝ)) ^ a * K) ?_
    (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (sum_geometric_two_le _) hk)
  refine sum_le_sum_of_injOn (fun m ↦ n - m) ?_ ?_ ?_ (fun _ _ _ ↦ by positivity)
  · intro m hm j hj he
    have := mem_range.1 hm
    have := mem_range.1 hj
    change n - m = n - j at he
    omega
  · intro a ha
    obtain ⟨m, _, rfl⟩ := mem_image.1 ha
    exact mem_range.2 (by omega)
  intro m hm
  have hmn := mem_range.1 hm
  let a : ℝ := n - (m : ℝ)
  have he : ((n - m : ℕ) : ℝ) = a := Nat.cast_sub hmn.le
  have ha : 0 ≤ a := he ▸ Nat.cast_nonneg _
  have hpow : (#(I m) : ℝ) ≤ exp (4 * log C.L * a) := by
    rw [show 4 * log C.L * a = (4 : ℕ) * (((n - m : ℕ) : ℝ) * log C.L) by
          rw [he]; push_cast; ring, exp_nat_mul, exp_nat_mul, exp_log (by linarith : 0 < (C.L : ℝ))]
    exact_mod_cast hI m hmn
  let H := exp (4 * log C.L * a)
  have hp : 0 < H := exp_pos _
  have hs : exp (-a) ≤ (1 / (2 : ℝ)) ^ (n - m) := by
    rw [← he, ← mul_neg_one, exp_nat_mul, exp_neg, ← one_div]
    exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num)
      (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1])) _
  refine le_trans (b := ∑ _i ∈ I m, exp (-a) * K / H) (sum_le_sum fun i hi ↦ ?_) ?_
  · obtain ⟨h₁, h₂⟩ := hd m hmn i hi
    refine (le_div_iff₀ hp).2 ?_
    have ht := mul_le_mul_of_nonneg_right (h.kept_age hmn hn hγ) (exp_pos (-(δ * d m i / 2))).le
    refine (mul_le_mul_of_nonneg_right ht hp.le).trans ?_
    have hu := mul_le_mul_of_nonneg_left (kept_age_decay ha hL hδ h₁ h₂ hr) hw
    change W * exp a * _ * H ≤ _
    unfold K H
    convert hu using 1 <;> ring
  · rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hp]
    exact (mul_le_mul hpow (mul_le_mul_of_nonneg_right hs hk) (by positivity) hp.le).trans_eq
      (mul_comm _ _)

end Ages

end CoreLean.WilsonLoop

end
