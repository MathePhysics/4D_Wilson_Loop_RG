/-
`lem:average-kernels` of BALABAN_CORE.tex, continued: `lem:block-average-transports` on the levels.

Part 6 of the declarations of `RelativeAverageKernels`, which imports all parts; the parts are a linear chain in the
original order.
-/
module

public import CoreLean.RelativeAverageKernelsUniform

@[expose] public section

open Matrix NormedSpace Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RelativeAverage

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  AxialStraightLattice BoxGeometry StraightExtension

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### `lem:block-average-transports` on the levels -/

/-- The points `x ∈ Bˡ(y)` of the level `0`, indexed by their offsets at the levels `l - 1, …, 0` (`p 0` the offset at the
level `l - 1`). -/
def ptB (h : ℕ) : (l : ℕ) → (Fin 4 → ℤ) → (Fin l → Pts h) → (Fin 4 → ℤ)
  | 0, y, _ => y
  | l + 1, y, p => ptB h l (y + Lz h ^ l • offP h (p 0)) (Fin.tail p)

/-- The composite transports `W(y, x) = 𝐔^{(l-1)}(y_l, y_{l-1})⋯𝐔^{(0)}(y_1, y_0)` of `Q'_l`. -/
def WB (h : ℕ) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)] (base : ∀ l, Site (nn l)) (V : ∀ l, Config N (nn l)) :
    (l : ℕ) → (Fin 4 → ℤ) → (Fin l → Pts h) → GLN
  | 0, _, _ => 1
  | l + 1, y, p => trans (V l) (img h (base l) l y) h (p 0) * WB h nn base V l (y + Lz h ^ l • offP h (p 0)) (Fin.tail p)

/-- The block of a point of the region of the level `l + 1` lies in the region of the level `l`. -/
lemma rg_site {h nl l : ℕ} {μ : Fin 4} {y : Fin 4 → ℤ} (hR : Rg h nl μ (l + 1) y) (xp : Pts h) :
    Rg h nl μ l (y + Lz h ^ l • offP h xp) := by
  have hstep : Hw h nl l = Hw h nl (l + 1) + Lz h ^ l * h := Hw_step
  have hQ : 0 < Lz h ^ l := pow_pos (Lz_pos h) l
  intro σ
  have a := hR σ
  have b := offP_inM h xp σ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hstep]
  have h1 : Lz h ^ l * (-(h : ℤ)) ≤ Lz h ^ l * offP h xp σ := mul_le_mul_of_nonneg_left b.1 hQ.le
  have h2 : Lz h ^ l * offP h xp σ ≤ Lz h ^ l * h := mul_le_mul_of_nonneg_left b.2 hQ.le
  constructor <;> nlinarith [a.1, a.2]

/-- **`lem:block-average-transports`, the identity**: if `λ_{l+1} = Q'(V_l)λ_l` on the regions, then
`λ_l(y) = L^{-4l} Σ_{x ∈ Bˡ(y)} Ad_{W(y,x)} λ_0(x)` on the region of every level, the sum over the offsets of the levels. -/
theorem block_composite (h nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)] (base : ∀ l, Site (nn l))
    (V : ∀ l, Config N (nn l)) (lam : ∀ l, Site (nn l) → Mat)
    (hlam : ∀ l, l < nl → ∀ y, Lat (Lz h) (l + 1) y → Rg h nl μ (l + 1) y →
      lam (l + 1) (img h (base (l + 1)) (l + 1) y) = blockAvg (V l) (lam l) (img h (base l) l y) h) :
    ∀ l, l ≤ nl → ∀ y, Lat (Lz h) l y → Rg h nl μ l y →
      lam l (img h (base l) l y) = ((((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹) ^ l •
        ∑ p : Fin l → Pts h, Ad (WB h nn base V l y p) (lam 0 (img h (base 0) 0 (ptB h l y p))) := by
  intro l
  induction l with
  | zero => intro _ y _ _; simp [WB, ptB, Ad]
  | succ l ih =>
    intro hl y hy hR
    have hll : l < nl := by omega
    have hyl := CoreLean.AxialStraightLattice.lat_le hy
    rw [hlam l hll y hy hR, blockAvg]
    have hpt : ∀ xp : Pts h, ofs (img h (base l) l y) (offP h xp) = img h (base l) l (y + Lz h ^ l • offP h xp) :=
      fun xp => img_add (base l) hyl _
    simp only [hpt]
    have hih : ∀ xp : Pts h, lam l (img h (base l) l (y + Lz h ^ l • offP h xp)) =
        ((((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹) ^ l • ∑ q : Fin l → Pts h,
          Ad (WB h nn base V l (y + Lz h ^ l • offP h xp) q)
            (lam 0 (img h (base 0) 0 (ptB h l (y + Lz h ^ l • offP h xp) q))) := fun xp =>
      ih hll.le _ (lat_add_smul hyl _) (rg_site hR xp)
    simp only [hih, Ad_smul, Ad_sum, ← Ad_mul, Finset.smul_sum, smul_smul]
    rw [← (Fin.consEquiv fun _ : Fin (l + 1) => Pts h).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xp _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [Fin.consEquiv_apply, WB, ptB, Fin.cons_zero, Fin.tail_cons, pow_succ]
    ring_nf


/-- The block average of the `0`-form which is `Z` at one point of the block and `0` elsewhere is `L⁻⁴` times the
transported `Z`. -/
lemma blockAvg_single_pt {n : ℕ} [NeZero n] {h : ℕ} (hn : 4 * h + 4 ≤ n) (V : Config N n) (z₀ : Site n) (xp : Pts h)
    (Z : Mat) :
    blockAvg V (fun z => if z = ofs z₀ (offP h xp) then Z else 0) z₀ h =
      (((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ • Ad (trans V z₀ h xp) Z := by
  simp only [blockAvg]
  congr 1
  rw [Finset.sum_eq_single xp]
  · rw [if_pos rfl]
  · intro x _ hx
    rw [if_neg]
    · simp [Ad]
    intro e
    apply hx
    have hb : ∀ v : Pts h, ∀ σ, -(h : ℤ) - 1 ≤ offP h v σ ∧ offP h v σ ≤ 3 * h + 2 := fun v σ => by
      have := offP_inM h v σ; constructor <;> omega
    have := RegularAverages.ofs_inj hn z₀ (hb x) (hb xp) e
    funext σ
    have hσ := congrFun this σ
    simp only [offP] at hσ
    exact Fin.ext (by omega)
  · intro h'; exact absurd (Finset.mem_univ xp) h'

/-- **The transports of the core's `𝐔` are near isometries** at both ends of the bond: with the transports of the
gauge field `U` (isometries, `trans_mem_G`), `‖Ad_{𝐔(c_±,x)}Z - Ad_{U(c_±,x)}Z‖ ≤ L⁴C‖aA'‖_{∞,box}‖Z‖`. -/
theorem trans_near_iso (h : ℕ) (μ : Fin 4) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h + 4 ≤ n → ∀ (y : Site n)
        [DecidablePred (InBoxB y h μ)] (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
          hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
        ∀ A' : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h μ ρ z → ‖A' ρ z‖ ≤ α₁) →
        ∀ (b : Bool) (xp : Pts h) (Z : Mat),
          ‖Ad (trans (moveC U A') (ofs y (endW h μ b)) h xp) Z - Ad (trans U (ofs y (endW h μ b)) h xp) Z‖ ≤
            C * α₁ * ‖Z‖ := by
  obtain ⟨c, Cq, hc, hCq, hlip⟩ := blockAvg_step_lip (N := N) h μ
  refine ⟨c, ((2 * h + 1 : ℕ) : ℝ) ^ 4 * Cq, hc, by positivity, ?_⟩
  intro n _ U hU hn y _ α₀ α₁ hα₀ hα₁ hα₀c hα₁c hplq A' hA b xp Z
  set z₀ := ofs y (endW h μ b)
  set lam : Site n → Mat := fun z => if z = ofs z₀ (offP h xp) then Z else 0
  have hA0 : ∀ ρ z, BoxBond y h μ ρ z → ‖(0 : Fin 4 → Site n → Mat) ρ z‖ ≤ α₁ := fun ρ z _ => by
    simp only [Pi.zero_apply, norm_zero]; exact hα₁
  have hl := hlip U hU hn y α₀ α₁ hα₀ hα₁ hα₀c hα₁c hplq A' 0 hA hA0 b lam ‖Z‖ (norm_nonneg _)
    (fun z _ => by simp only [lam]; split_ifs; exacts [le_rfl, by rw [norm_zero]; exact norm_nonneg _])
  rw [moveC_zero, blockAvg_single_pt hn, blockAvg_single_pt hn, ← smul_sub, norm_smul, sub_zero] at hl
  have hL : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) ^ 4 := by positivity
  rw [norm_inv, norm_pow, Complex.norm_natCast] at hl
  have hRA : ‖restrictF A' (InBoxB y h μ)‖ ≤ α₁ := norm_restrictF_box_le hα₁ hA
  calc ‖Ad (trans (moveC U A') z₀ h xp) Z - Ad (trans U z₀ h xp) Z‖
      = ((2 * h + 1 : ℕ) : ℝ) ^ 4 * ((((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ *
          ‖Ad (trans (moveC U A') z₀ h xp) Z - Ad (trans U z₀ h xp) Z‖) := by field_simp
    _ ≤ ((2 * h + 1 : ℕ) : ℝ) ^ 4 * (Cq * ‖restrictF A' (InBoxB y h μ)‖ * ‖Z‖) :=
        mul_le_mul_of_nonneg_left hl hL.le
    _ ≤ ((2 * h + 1 : ℕ) : ℝ) ^ 4 * (Cq * α₁ * ‖Z‖) := by gcongr
    _ = ((2 * h + 1 : ℕ) : ℝ) ^ 4 * Cq * α₁ * ‖Z‖ := by ring


/-- **`lem:block-average-transports`, the bounds**: for gauge fields `U_l` with values in `G`, backgrounds
`V_l = e^{iA'_l}U_l` with data at most `c` and `‖A'_l‖ ≤ eL^{-(n-l)}` on the boxes, and `2CL⁴e ≤ log 2`, the composite
transports satisfy `‖Ad_{W(y,x)}^{±1}Z‖ ≤ 2‖Z‖` at every point `y` of the region of every level. With `block_composite`
this is the lemma: `(Q'_nλ)(y) = L^{-4n}Σ_{x ∈ Bⁿ(y)}Ad_{W(y,x)}λ(x)` with near-isometric `Ad_{W(y,x)}^{±1}`. -/
theorem block_transports_bound (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U V : ∀ l, Config N (nn l))
      (A' : ∀ l, Fin 4 → Site (nn l) → Mat) (a₀ a₁ : ℕ → ℝ) (e : ℝ),
      (∀ l, IsGField G (U l)) →
      (∀ l, l < nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        V l ν (img h (base l) l x) = moveC (U l) (A' l) ν (img h (base l) l x)) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        (∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
          hs (((plaq (U l) μ' ν' z : GLN) : Mat) - 1) ≤ a₀ l) ∧
        (∀ ν z, BoxBond (img h (base l) l x) h ρ ν z → ‖A' l ν z‖ ≤ a₁ l)) →
      (∀ l, l < nl → 0 ≤ a₀ l ∧ 0 ≤ a₁ l ∧ a₀ l ≤ c ∧ a₁ l ≤ e * ((((2 * h + 1 : ℕ) : ℝ)) ^ (nl - l))⁻¹) →
      0 ≤ e → e ≤ c → 2 * C * e ≤ Real.log 2 →
      ∀ l, l ≤ nl → ∀ y, Lat (Lz h) l y → Rg h nl μ l y → ∀ (p : Fin l → Pts h) (Z : Mat),
        ‖Ad (WB h nn base V l y p) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (WB h nn base V l y p)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
  classical
  choose cn Cn hcn hCn hni using fun ρ : Fin 4 => trans_near_iso (N := N) h ρ
  choose cg hcg hmem using fun ρ : Fin 4 => trans_mem_G (N := N) G hG h ρ
  set c := min (Finset.univ.inf' Finset.univ_nonempty cn) (Finset.univ.inf' Finset.univ_nonempty cg)
  set C := Finset.univ.sup' Finset.univ_nonempty Cn
  have hcn' : ∀ ρ, c ≤ cn ρ := fun ρ => (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ ρ))
  have hcg' : ∀ ρ, c ≤ cg ρ := fun ρ => (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ ρ))
  have hCn' : ∀ ρ, Cn ρ ≤ C := fun ρ => Finset.le_sup' _ (Finset.mem_univ ρ)
  have hc0 : 0 < c := lt_min ((Finset.lt_inf'_iff _).2 fun ρ _ => hcn ρ) ((Finset.lt_inf'_iff _).2 fun ρ _ => hcg ρ)
  have hC0 : 0 ≤ C := (hCn 0).trans (hCn' 0)
  refine ⟨c, C, hc0, hC0, ?_⟩
  intro nl μ nn _ hn base U V A' a₀ a₁ e hUG hVU hdat ha he hec hCe
  have hU : ∀ l, (U l).IsGaugeField := fun l => (hUG l).gauge
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLr
  have hL3 : 3 ≤ Lr := by rw [hLr]; push_cast; have : (1 : ℝ) ≤ h := by exact_mod_cast hh
                          linarith
  have hp1 : ∀ m, (Lr ^ m)⁻¹ ≤ 1 := fun m => inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  set ε : ℕ → ℝ := fun l => if l < nl then C * a₁ l else 0 with hε
  have hε0 : ∀ l, 0 ≤ ε l := fun l => by
    simp only [hε]; split_ifs with hl
    · exact mul_nonneg hC0 (ha l hl).2.1
    · exact le_rfl
  have hεsum : ∑ m ∈ Finset.range nl, ε m ≤ C * e / 2 := by
    have hg := geom_partial hL3 nl nl le_rfl
    simp only [Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at hg
    calc ∑ m ∈ Finset.range nl, ε m ≤ ∑ m ∈ Finset.range nl, C * e * (Lr ^ (nl - m))⁻¹ :=
          Finset.sum_le_sum fun m hm => by
            have hm' := Finset.mem_range.1 hm
            simp only [hε, if_pos hm']
            have := (ha m hm').2.2.2
            nlinarith [mul_le_mul_of_nonneg_left this hC0]
      _ = C * e * ∑ m ∈ Finset.range nl, (Lr ^ (nl - m))⁻¹ := by rw [Finset.mul_sum]
      _ ≤ C * e * (1 / 2) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by ring
  -- the invariant: `‖Ad_{W}^{±1}Z‖ ≤ exp(2Σ_{m<l}ε_m)‖Z‖`
  have hinv : ∀ l, l ≤ nl → ∀ y, Lat (Lz h) l y → Rg h nl μ l y → ∀ (p : Fin l → Pts h) (Z : Mat),
      ‖Ad (WB h nn base V l y p) Z‖ ≤ Real.exp (2 * ∑ m ∈ Finset.range l, ε m) * ‖Z‖ ∧
      ‖Ad (WB h nn base V l y p)⁻¹ Z‖ ≤ Real.exp (2 * ∑ m ∈ Finset.range l, ε m) * ‖Z‖ := by
    intro l
    induction l with
    | zero => intro _ y _ _ p Z; simp [WB, Ad]
    | succ l ih =>
      intro hl y hy hR p Z
      have hll : l < nl := by omega
      have hn2 : 4 * h + 2 ≤ nn l := by have := hn l; omega
      obtain ⟨ha0, ha1, ha0c, ha1e⟩ := ha l hll
      have ha1c : a₁ l ≤ e := by have := hp1 (nl - l); nlinarith
      obtain ⟨x', b, hx', r0, r1, hb⟩ := rg_end_img (base l) hl hy hR
      obtain ⟨hpl, hA⟩ := hdat l hll μ x' hx' r0 r1
      set z₀ := ofs (img h (base l) l x') (endW h μ b)
      -- the transport of the step
      have ht : ∀ xx, trans (V l) z₀ h xx = trans (moveC (U l) (A' l)) z₀ h xx :=
        trans_local hn2 fun ν z h1 h2 => by
          obtain ⟨x'', hx'', s0, s1, rfl⟩ := box_site (hn l) (base l) hx' r0 r1 (boxBond_of_end hn2 b h1 h2)
          exact hVU l hll ν x'' hx'' s0 s1
      have hiso : ∀ W : Mat, ‖Ad (trans (U l) z₀ h (p 0)) W‖ = ‖W‖ := fun W =>
        SupportCont.opNorm_Ad_unitary (G.unitary _ (hmem μ (U l) (hUG l) (hn l) (img h (base l) l x') (a₀ l) ha0
          (ha0c.trans (hcg' μ)) hpl b (p 0))) W
      have hεl : ε l = C * a₁ l := by simp only [hε, if_pos hll]
      have hεle : ε l ≤ 1 / 2 := by
        rw [hεl]
        have : C * a₁ l ≤ C * e := mul_le_mul_of_nonneg_left ha1c hC0
        have := Real.log_two_lt_d9
        linarith
      have hclose : ∀ W : Mat, ‖Ad (trans (moveC (U l) (A' l)) z₀ h (p 0)) W - Ad (trans (U l) z₀ h (p 0)) W‖ ≤
          ε l * ‖W‖ := fun W => by
        refine (hni μ (U l) (hU l) (hn l) (img h (base l) l x') (a₀ l) (a₁ l) ha0 ha1 (ha0c.trans (hcn' μ))
          ((ha1c.trans hec).trans (hcn' μ)) hpl (A' l) hA b (p 0) W).trans ?_
        rw [hεl]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCn' μ) ha1) (norm_nonneg _)
      have hT := BlockAverageTransports.near_iso (hε0 l) hεle hiso hclose
      have hih := ih hll.le (y + Lz h ^ l • offP h (p 0)) (lat_add_smul (CoreLean.AxialStraightLattice.lat_le hy) _) (rg_site hR (p 0))
        (Fin.tail p)
      have hWdef : WB h nn base V (l + 1) y p =
          trans (moveC (U l) (A' l)) z₀ h (p 0) * WB h nn base V l (y + Lz h ^ l • offP h (p 0)) (Fin.tail p) := by
        simp only [WB, hb, ht]
      rw [hWdef, Finset.sum_range_succ, mul_add, Real.exp_add]
      constructor
      · rw [Ad_mul]
        calc ‖Ad (trans (moveC (U l) (A' l)) z₀ h (p 0)) (Ad (WB h nn base V l (y + Lz h ^ l • offP h (p 0))
              (Fin.tail p)) Z)‖
            ≤ Real.exp (2 * ε l) * ‖Ad (WB h nn base V l (y + Lz h ^ l • offP h (p 0)) (Fin.tail p)) Z‖ :=
              (hT _).1
          _ ≤ Real.exp (2 * ε l) * (Real.exp (2 * ∑ m ∈ Finset.range l, ε m) * ‖Z‖) :=
              mul_le_mul_of_nonneg_left (hih Z).1 (Real.exp_pos _).le
          _ = _ := by ring
      · rw [_root_.mul_inv_rev, Ad_mul]
        calc ‖Ad (WB h nn base V l (y + Lz h ^ l • offP h (p 0)) (Fin.tail p))⁻¹
              (Ad (trans (moveC (U l) (A' l)) z₀ h (p 0))⁻¹ Z)‖
            ≤ Real.exp (2 * ∑ m ∈ Finset.range l, ε m) * ‖Ad (trans (moveC (U l) (A' l)) z₀ h (p 0))⁻¹ Z‖ :=
              (hih _).2
          _ ≤ Real.exp (2 * ∑ m ∈ Finset.range l, ε m) * (Real.exp (2 * ε l) * ‖Z‖) :=
              mul_le_mul_of_nonneg_left (hT Z).2 (Real.exp_pos _).le
          _ = _ := by ring
  intro l hl y hy hR p Z
  obtain ⟨h1, h2⟩ := hinv l hl y hy hR p Z
  have hs : ∑ m ∈ Finset.range l, ε m ≤ ∑ m ∈ Finset.range nl, ε m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl) fun m _ _ => hε0 m
  have hexp : Real.exp (2 * ∑ m ∈ Finset.range l, ε m) ≤ 2 := by
    calc Real.exp (2 * ∑ m ∈ Finset.range l, ε m) ≤ Real.exp (Real.log 2) := by
          apply Real.exp_le_exp.2
          have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
          linarith [hs, hεsum]
      _ = 2 := Real.exp_log (by norm_num)
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)),
    h2.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))⟩


/-- The bound of `lem:block-average-transports` in the Hilbert–Schmidt norm: `‖Ad_WZ‖ ≤ 2‖Z‖` for all `Z` gives
`|Ad_WZ| ≤ 2√N|Z|` (`lem:norms`(i)). -/
lemma hs_Ad_of_op (hN : 0 < N) {W : GLN} (hW : ∀ Z : Mat, ‖Ad W Z‖ ≤ 2 * ‖Z‖) (Z : Mat) :
    hs (Ad W Z) ≤ 2 * Real.sqrt N * hs Z :=
  calc hs (Ad W Z) ≤ ‖Ad W Z‖ := hs_le_opNorm hN _
    _ ≤ 2 * ‖Z‖ := hW Z
    _ ≤ 2 * (Real.sqrt N * hs Z) := mul_le_mul_of_nonneg_left (opNorm_le_sqrt_mul_hs Z) (by norm_num)
    _ = 2 * Real.sqrt N * hs Z := by ring

/-- **`prop:relative-average-order`(iv) and (vi) from the data on `T^{(i)}`**: under the hypotheses of `order_levels`,
`‖(1/i) log v_n(A)(y)‖ ≤ C₁‖a_jA‖` at the sites of the last level and
`‖M^n(e^{ia_iA}𝐔)(c)M^n(𝐔)(c)⁻¹ - id‖ ≤ 8(2C₁ + 2)‖a_jA‖` at its bonds. -/
theorem relative_average_order_iv_vi (G : GaugeGroup N) (hG : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C₁ : ℝ, 0 < c ∧ 0 ≤ C₁ ∧ ∀ (nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U V W : ∀ l, Config N (nn l))
      (B' B : ∀ l, Fin 4 → Site (nn l) → Mat) (g' g : ∀ l, Site (nn l) → GLN) (α₀ t' t : ℝ),
      (∀ l, IsGField G (U l)) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        U (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = avgM (U l) (img h (base l) l x) ρ h ∧
        V (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = avgM (V l) (img h (base l) l x) ρ h ∧
        W (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = avgM (W l) (img h (base l) l x) ρ h ∧
        B' (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = relLog (U l) (B' l) (img h (base l) l x) ρ h ∧
        B (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = relLog (V l) (B l) (img h (base l) l x) ρ h) →
      (∀ l, l < nl → ∀ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        g' (l + 1) (img h (base (l + 1)) (l + 1) x) =
          g' l (img h (base l) l x) * siteFactor (U l) (B' l) (img h (base l) l x) h ∧
        g (l + 1) (img h (base (l + 1)) (l + 1) x) =
          g l (img h (base l) l x) * siteFactor (V l) (B l) (img h (base l) l x) h) →
      (∀ z, g' 0 z = 1) → (∀ z, g 0 z = 1) →
      (∀ ρ x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Lz h ^ 0 • Pi.single ρ 1) →
        V 0 ρ (img h (base 0) 0 x) = moveC (U 0) (B' 0) ρ (img h (base 0) 0 x) ∧
        W 0 ρ (img h (base 0) 0 x) = moveC (V 0) (B 0) ρ (img h (base 0) 0 x) ∧
        ‖B' 0 ρ (img h (base 0) 0 x)‖ ≤ t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ nl)⁻¹ ∧
        ‖B 0 ρ (img h (base 0) 0 x)‖ ≤ t * ((((2 * h + 1 : ℕ) : ℝ)) ^ nl)⁻¹) →
      (∀ μ' ν' x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Pi.single μ' 1) →
        Rg h nl μ 0 (x + Pi.single ν' 1) → Rg h nl μ 0 (x + Pi.single μ' 1 + Pi.single ν' 1) →
        hs (((plaq (U 0) μ' ν' (img h (base 0) 0 x) : GLN) : Mat) - 1) ≤
          α₀ * ((((2 * h + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ nl) →
      0 ≤ α₀ → 0 ≤ t' → 0 ≤ t → α₀ ≤ c → t' ≤ c → t ≤ c →
      (∀ x, Lat (Lz h) nl x → Rg h nl μ nl x →
        ‖(1 / Complex.I) • LogM ((g nl (img h (base nl) nl x) : GLN) : Mat)‖ ≤ C₁ * t) ∧
      (∀ ρ x, Lat (Lz h) nl x → Rg h nl μ nl x → Rg h nl μ nl (x + Lz h ^ nl • Pi.single ρ 1) →
        ‖((W nl ρ (img h (base nl) nl x) * (V nl ρ (img h (base nl) nl x))⁻¹ : GLN) : Mat) - 1‖ ≤
          8 * (2 * C₁ + 2) * t) := by
  obtain ⟨c, C₁, Ko, hc, hC₁, hKo, hlev⟩ := order_levels G hG hN h hh
  refine ⟨min (min c (1 / (64 * (C₁ + 1)))) (1 / (4 * (Ko + 1))), C₁,
    lt_min (lt_min hc (by positivity)) (by positivity), hC₁, ?_⟩
  intro nl μ nn _ hn base U V W B' B g' g α₀ t' t hUG hrel hgrel hg'0 hg0 h0 hbase hα₀ ht' ht hα₀c ht'c htc
  have k1 : min (min c (1 / (64 * (C₁ + 1)))) (1 / (4 * (Ko + 1))) ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : min (min c (1 / (64 * (C₁ + 1)))) (1 / (4 * (Ko + 1))) ≤ 1 / (64 * (C₁ + 1)) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have k3 : min (min c (1 / (64 * (C₁ + 1)))) (1 / (4 * (Ko + 1))) ≤ 1 / (4 * (Ko + 1)) := min_le_right _ _
  have hlv := hlev nl μ nn hn base U V W B' B g' g α₀ t' t hUG hrel hgrel hg'0 hg0 h0 hbase hα₀ ht' ht
    (hα₀c.trans k1) (ht'c.trans k1) (htc.trans k1) nl le_rfl
  obtain ⟨hform, hgau⟩ := hlv
  simp only [Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at hform hgau
  have hC1t : C₁ * t ≤ 1 / 64 := by
    calc C₁ * t ≤ (C₁ + 1) * (1 / (64 * (C₁ + 1))) := mul_le_mul (by linarith) (htc.trans k2) ht (by positivity)
      _ = 1 / 64 := by field_simp
  have ht64 : t ≤ 1 / 64 := by
    calc t ≤ 1 / (64 * (C₁ + 1)) := htc.trans k2
      _ ≤ 1 / 64 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hKt : Ko * t' ≤ 1 / 4 := by
    calc Ko * t' ≤ (Ko + 1) * (1 / (4 * (Ko + 1))) := mul_le_mul (by linarith) (ht'c.trans k3) ht' (by positivity)
      _ = 1 / 4 := by field_simp
  refine ⟨fun x hx hR => ?_, fun ρ x hx q0 q1 => ?_⟩
  · obtain ⟨G', hG', hGn⟩ := hgau x hx hR
    have hlt : ‖G'‖ < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    rw [order_iv hG' hlt]; exact hGn
  · obtain ⟨⟨A'l, hVA, hA'n⟩, hWf, hBn⟩ := hform ρ x hx q0 q1
    obtain ⟨Gm, hGm, hGmn⟩ := hgau x hx q0
    obtain ⟨Gp, hGp, hGpn⟩ := hgau _ (lat_add_smul hx _) q1
    rw [← img_unit (base nl) hx] at hGp
    have hU := (hUG nl).gauge ρ (img h (base nl) nl x)
    have hA8 : ‖Complex.I • A'l‖ ≤ 1 / 4 := by rw [CoreLean.norm_I_smul]; linarith
    have hE : ‖exp (Complex.I • A'l)‖ ≤ 2 := by
      have := norm_exp_le' (Complex.I • A'l)
      have h2 : Real.exp ‖Complex.I • A'l‖ ≤ 2 := by
        calc Real.exp ‖Complex.I • A'l‖ ≤ Real.exp (1 / 4) := Real.exp_le_exp.2 hA8
          _ ≤ 2 := by have := exp_half_le_two; have := Real.exp_le_exp.2 (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num)
                      linarith
      linarith
    have hE' : ‖exp (-(Complex.I • A'l))‖ ≤ 2 := by
      have := norm_exp_le' (-(Complex.I • A'l))
      have h2 : Real.exp ‖-(Complex.I • A'l)‖ ≤ 2 := by
        rw [norm_neg]
        calc Real.exp ‖Complex.I • A'l‖ ≤ Real.exp (1 / 4) := Real.exp_le_exp.2 hA8
          _ ≤ 2 := by have := exp_half_le_two; have := Real.exp_le_exp.2 (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num)
                      linarith
      linarith
    have hU1 : ‖((U nl ρ (img h (base nl) nl x) : GLN) : Mat)‖ ≤ 1 := by
      have := opNorm_unitary_mul ((U nl ρ (img h (base nl) nl x) : GLN) : Mat) 1 1 hU (Submonoid.one_mem _)
      simp only [mul_one] at this
      rw [this]; exact norm_one_mat_le
    have hUi1 : ‖(((U nl ρ (img h (base nl) nl x))⁻¹ : GLN) : Mat)‖ ≤ 1 := by
      have := opNorm_unitary_mul (((U nl ρ (img h (base nl) nl x))⁻¹ : GLN) : Mat) 1 1
        (SupportCont.unitary_inv hU) (Submonoid.one_mem _)
      simp only [mul_one] at this
      rw [this]; exact norm_one_mat_le
    have hVv : ((V nl ρ (img h (base nl) nl x) : GLN) : Mat) =
        exp (Complex.I • A'l) * ((U nl ρ (img h (base nl) nl x) : GLN) : Mat) := by
      rw [hVA, Units.val_mul, expU_val]
    have hViv : (((V nl ρ (img h (base nl) nl x))⁻¹ : GLN) : Mat) =
        (((U nl ρ (img h (base nl) nl x))⁻¹ : GLN) : Mat) * exp (-(Complex.I • A'l)) := by
      rw [hVA, _root_.mul_inv_rev, Units.val_mul, expU_inv_val]
    have hV : ‖((V nl ρ (img h (base nl) nl x) : GLN) : Mat)‖ ≤ 2 := by
      rw [hVv]
      calc ‖exp (Complex.I • A'l) * ((U nl ρ (img h (base nl) nl x) : GLN) : Mat)‖
          ≤ ‖exp (Complex.I • A'l)‖ * ‖((U nl ρ (img h (base nl) nl x) : GLN) : Mat)‖ := norm_mul_le _ _
        _ ≤ 2 * 1 := mul_le_mul hE hU1 (norm_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    have hVi : ‖(((V nl ρ (img h (base nl) nl x))⁻¹ : GLN) : Mat)‖ ≤ 2 := by
      rw [hViv]
      calc ‖(((U nl ρ (img h (base nl) nl x))⁻¹ : GLN) : Mat) * exp (-(Complex.I • A'l))‖
          ≤ ‖(((U nl ρ (img h (base nl) nl x))⁻¹ : GLN) : Mat)‖ * ‖exp (-(Complex.I • A'l))‖ := norm_mul_le _ _
        _ ≤ 1 * 2 := mul_le_mul hUi1 hE' (norm_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    exact order_vi (W nl) (V nl) (B nl) (g nl) hWf hGm hGp hGmn hGpn hBn (by linarith) (by linarith) hV hVi


/-- **The remark after `lem:block-average-transports`**: if `λ_l(y) = L^{-4l}Σ_{x ∈ Bˡ(y)}Ad_{W(y,x)}λ_0(x)` with
`‖Ad_{W(y,x)}Z‖ ≤ 2‖Z‖` and `‖λ_0‖ ≤ s` on the block, then `‖λ_l(y)‖ ≤ 2s`: `‖(Q'_lλ)(y)‖ ≤ 2‖λ‖_{∞,Bˡ(y)}`. -/
lemma block_average_bound {h l : ℕ} (W : (Fin l → Pts h) → GLN) (f : (Fin l → Pts h) → Mat) {s : ℝ}
    (hW : ∀ p Z, ‖Ad (W p) Z‖ ≤ 2 * ‖Z‖) (hf : ∀ p, ‖f p‖ ≤ s) :
    ‖((((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹) ^ l • ∑ p : Fin l → Pts h, Ad (W p) (f p)‖ ≤ 2 * s := by
  have hcard : (Finset.univ : Finset (Fin l → Pts h)).card = ((2 * h + 1) ^ 4) ^ l := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp [Pts, Fintype.card_fun, Fintype.card_fin]
  have hs : 0 ≤ s := (norm_nonneg _).trans (hf (fun _ => 0))
  have hL : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) ^ 4 := by positivity
  rw [norm_smul, norm_pow, norm_inv, norm_pow, Complex.norm_natCast]
  have hsum : ‖∑ p : Fin l → Pts h, Ad (W p) (f p)‖ ≤ (((2 * h + 1 : ℕ) : ℝ) ^ 4) ^ l * (2 * s) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p : Fin l → Pts h, ‖Ad (W p) (f p)‖ ≤ ∑ _p : Fin l → Pts h, 2 * s :=
          Finset.sum_le_sum fun p _ => (hW p (f p)).trans (by linarith [hf p])
      _ = (((2 * h + 1 : ℕ) : ℝ) ^ 4) ^ l * (2 * s) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
  calc ((((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹) ^ l * ‖∑ p : Fin l → Pts h, Ad (W p) (f p)‖
      ≤ ((((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹) ^ l * ((((2 * h + 1 : ℕ) : ℝ) ^ 4) ^ l * (2 * s)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * s := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hL.ne', one_pow, one_mul]

end RelativeAverage
end CoreLean

end
