/-
`lem:average-kernels` of BALABAN_CORE.tex, continued: the holomorphy of the site factors and of the gauge transformations of the levels.

Part 4 of the declarations of `RelativeAverageKernels`, which imports all parts; the parts are a linear chain in the
original order.
-/
import CoreLean.RelativeAverageKernelsDeriv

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

/-! ### The holomorphy of the site factors and of the gauge transformations of the levels -/

/-- `sExp(𝐔_X, B, c₊)` is holomorphic in the pair where the conditions hold. -/
lemma sExp_pair_differentiableAt_end {n : ℕ} [NeZero n] {y : Site n} {μ : Fin 4} {h : ℕ} {p₀ : PairSp N n}
    (hcp : Cond (N := N) y μ h p₀) :
    DifferentiableAt ℂ (fun p : PairSp N n => sExp (UX (N := N) p.1) p.2 (cPlus y μ h) h) p₀ := by
  have htA : ∀ x : Pts h, DifferentiableAt ℂ (fun p : PairSp N n =>
      ((trans (moveC (UX (N := N) p.1) p.2) (cPlus y μ h) h x : GLN) : Mat)) p₀ := fun x =>
    trans_differentiableAt (fun p : PairSp N n => moveC (UX (N := N) p.1) p.2)
      (UXB_hV p₀) (cPlus y μ h) h x (hcp.gA1.1 x) ((hcp.gA1.2 x).trans (by norm_num))
  have ht : ∀ x : Pts h, DifferentiableAt ℂ (fun p : PairSp N n =>
      ((trans (UX (N := N) p.1) (cPlus y μ h) h x : GLN) : Mat)) p₀ := fun x =>
    trans_differentiableAt (fun p : PairSp N n => UX (N := N) p.1)
      (UX_hV p₀) (cPlus y μ h) h x (hcp.g1.1 x) ((hcp.g1.2 x).trans (by norm_num))
  unfold sExp
  have hs : DifferentiableAt ℂ (fun p : PairSp N n => ∑ x : Pts h,
      LogM ((trans (moveC (UX (N := N) p.1) p.2) (cPlus y μ h) h x *
        (trans (UX (N := N) p.1) (cPlus y μ h) h x)⁻¹ : GLN) : Mat)) p₀ := by
    refine DifferentiableAt.fun_sum fun x _ => ?_
    have hL := (analyticOnNhd_LogM (N := N) _ (hcp.q1 x)).differentiableAt
    have hm : DifferentiableAt ℂ (fun p : PairSp N n =>
        ((trans (moveC (UX (N := N) p.1) p.2) (cPlus y μ h) h x *
          (trans (UX (N := N) p.1) (cPlus y μ h) h x)⁻¹ : GLN) : Mat)) p₀ := by
      simp only [Units.val_mul]
      exact (htA x).mul (inv_differentiableAt (ht x))
    exact DifferentiableAt.comp (g := LogM (N := N)) p₀ hL hm
  exact hs.fun_const_smul _

/-- **The exponents of the site factors are holomorphic near small `B`** for the core's `𝐔`, at both ends of the bond. -/
theorem sExp_core_differentiableAt (h : ℕ) (μ : Fin 4) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h + 4 ≤ n → ∀ (y : Site n)
        [DecidablePred (InBoxB y h μ)] (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
          hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
        ∀ A' : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h μ ρ z → ‖A' ρ z‖ ≤ α₁) →
        ∀ (b : Bool) (B₀ : Fin 4 → Site n → Mat), ‖restrictF B₀ (InBoxB y h μ)‖ < c →
          DifferentiableAt ℂ (fun B => sExp (moveC U A') B (ofs y (endW h μ b)) h) B₀ := by
  obtain ⟨ci, hci, hpol⟩ := uniform_polydisc (N := N) h μ
  set K := redK N h
  have hK4 : 4 ≤ K := four_le_redK N h
  have hKpos : 0 < K := by linarith
  set c := min (min (ci / (2 * K)) (1 / (8 * K))) ci with hc_def
  have hc1 : c ≤ ci / (2 * K) := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ 1 / (8 * K) := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ ci := min_le_right _ _
  refine ⟨c, lt_min (lt_min (by positivity) (by positivity)) hci, ?_⟩
  intro n _ U hU hn y _ α₀ α₁ hα₀ hα₁ hα₀c hα₁c hplq A' hA b B₀ hB₀
  classical
  have hn2 : 4 * h + 2 ≤ n := by omega
  obtain ⟨X, hXc, -, hag, -, -⟩ := reduce_box_supp hU hn y μ hα₀ hα₁ hα₀c hα₁c hc2 hplq A' hA
  have hKc : K * c ≤ ci / 2 := by
    calc K * c ≤ K * (ci / (2 * K)) := mul_le_mul_of_nonneg_left hc1 hKpos.le
      _ = ci / 2 := by field_simp
  have hXci : ‖X‖ < ci := by linarith
  set u := uG U y h
  have hu : ∀ z, ((u z : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := fun z => hol_unitary' U hU _
  set W := moveC U A'
  set z₀ := ofs y (endW h μ b)
  set P := restrictBoxL (N := N) y h μ
  have hPB : ∀ B, P B = restrictF B (InBoxB y h μ) := fun B => rfl
  have hAdF : ∀ B, AdFL u B = AdF u B := fun B => rfl
  -- the bonds of the block of `z₀` lie in the box
  have hbb : ∀ ν z, Bm z₀ h z → Bm z₀ h (z + unit n ν) → BoxBond y h μ ν z := fun ν z h1 h2 =>
    boxBond_of_end hn2 b h1 h2
  -- `sExp` of `𝐔` at `z₀` reads `B` on the box only
  have hloc : ∀ B, sExp W B z₀ h = sExp W (P B) z₀ h := fun B => by
    rw [sExp_local hn2 W B, sExp_local hn2 W (P B)]
    congr 1
    funext ν z
    simp only [restrictF, hPB]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; exact h2 (hbb ν z h1.1 h1.2)) | skip
  -- the axial gauge on a neighbourhood
  set g : (Fin 4 → Site n → Mat) → Mat :=
    fun B => Ad (u z₀)⁻¹ (sExp (UX (N := N) X) (AdFL u (P B)) z₀ h) with hg
  have hgd : DifferentiableAt ℂ g B₀ := by
    have hcond0 : Cond (N := N) y μ h (X, AdFL u (P B₀)) :=
      hpol y X _ hXci (by rw [hAdF, hPB, norm_AdF_unitary hu]; linarith)
    have hs : DifferentiableAt ℂ (fun B => sExp (UX (N := N) X) (AdFL u (P B)) z₀ h) B₀ := by
      have hlin : DifferentiableAt ℂ (fun B : Fin 4 → Site n → Mat => ((X, AdFL u (P B)) : PairSp N n)) B₀ :=
        (differentiableAt_const X).prodMk ((AdFL u).comp P).differentiableAt
      cases b
      · have hd := sExp_pair_differentiableAt hcond0
        have e : z₀ = y := by simp only [z₀, endW, Bool.false_eq_true, ↓reduceIte, ofs_zero]
        rw [e]
        exact DifferentiableAt.comp (f := fun B : Fin 4 → Site n → Mat => ((X, AdFL u (P B)) : PairSp N n)) B₀ hd hlin
      · have hd := sExp_pair_differentiableAt_end hcond0
        exact DifferentiableAt.comp (f := fun B : Fin 4 → Site n → Mat => ((X, AdFL u (P B)) : PairSp N n)) B₀ hd hlin
    simp only [hg, Ad]
    exact ((differentiableAt_const _).mul hs).mul (differentiableAt_const _)
  have hopen : IsOpen {B : Fin 4 → Site n → Mat | ‖P B‖ < c} :=
    isOpen_lt (continuous_norm.comp P.continuous) continuous_const
  have hev : (fun B => sExp W B z₀ h) =ᶠ[𝓝 B₀] g := by
    filter_upwards [hopen.mem_nhds (show ‖P B₀‖ < c by rw [hPB]; exact hB₀)] with B hB
    have hB' : ‖P B‖ < c := hB
    have hcond := hpol y X (AdF u (P B)) hXci (by rw [norm_AdF_unitary hu]; linarith)
    -- `GoodAt` at `z₀` for `𝐔` and for `e^{iPB}𝐔`
    have hboxR : ∀ ν z, (Bm y h z ∨ Bp y h μ z) → (Bm y h (z + unit n ν) ∨ Bp y h μ (z + unit n ν)) →
        ((moveC W (P B)).gauge u) ν z = moveC (UX (N := N) X) (AdF u (P B)) ν z := fun ν z h1 h2 => by
      rw [← moveC_gauge]
      simp only [moveC]
      rw [hag ν z ⟨h1, h2⟩]
    have hgW : GoodAt W z₀ h := by
      refine (goodAt_gauge hu).1 ((goodAt_local hn2 fun ν z h1 h2 => hag ν z (hbb ν z h1 h2)).2 ?_)
      cases b
      · simpa only [z₀, endW, Bool.false_eq_true, ↓reduceIte, ofs_zero] using hcond.g0
      · exact hcond.g1
    have hgB : GoodAt (moveC W (P B)) z₀ h := by
      refine (goodAt_gauge hu).1 ((goodAt_local hn2 fun ν z h1 h2 => hboxR ν z (hbb ν z h1 h2).1
        (hbb ν z h1 h2).2).2 ?_)
      cases b
      · simpa only [z₀, endW, Bool.false_eq_true, ↓reduceIte, ofs_zero] using hcond.gA0
      · exact hcond.gA1
    have hcov := sExp_gauge W u (P B) z₀ h
      (fun Z => by rw [SupportCont.opNorm_Ad_unitary (hu _)]; linarith [norm_nonneg Z])
      hgW.expsG_le hgB.expsG_le
    have hloc2 : sExp (W.gauge u) (AdF u (P B)) z₀ h = sExp (UX (N := N) X) (AdF u (P B)) z₀ h :=
      sExp_local_V hn2 _ fun ν z h1 h2 => hag ν z (hbb ν z h1 h2)
    simp only [hg, hAdF]
    rw [hloc B, ← hloc2, hcov, ← Ad_mul', inv_mul_cancel]
    simp [Ad]
  exact (hev.differentiableAt_iff).2 hgd


open Classical in
/-- The exponent of the site factor at an end of the bond reads the form on the box of the bond only. -/
lemma sExp_end_local {n : ℕ} [NeZero n] {h : ℕ} (hn : 4 * h + 2 ≤ n) {y : Site n} {μ : Fin 4} (V : Config N n)
    (B : Fin 4 → Site n → Mat) (b : Bool) :
    sExp V B (ofs y (endW h μ b)) h = sExp V (restrictF B (InBoxB y h μ)) (ofs y (endW h μ b)) h := by
  rw [sExp_local hn V B, sExp_local hn V (restrictF B (InBoxB y h μ))]
  congr 1
  funext ν z
  simp only [restrictF]
  split_ifs with h1 h2
  · rfl
  · exact absurd (boxBond_of_end hn b h1.1 h1.2) h2
  · rfl

open Classical in
/-- **`prop:relative-average-order`(i), the holomorphy of the gauge transformations `𝐠_l`** (and so of `v_n`): for families
`a ↦ B(a)`, `a ↦ 𝐠(a)` with `𝐠(a)_{l+1} = 𝐠(a)_l v_{V_l}(B(a)_l)` on the regions, the forms holomorphic at `a₀` on the
regions (`forms_differentiableAt`) and small there, and `𝐠(a)_0` holomorphic, the values of `𝐠(a)_l` are holomorphic at
`a₀` on the region of every level. -/
theorem gauge_differentiableAt (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U V : ∀ l, Config N (nn l))
      (A' : ∀ l, Fin 4 → Site (nn l) → Mat) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (Bf : E → ∀ l, Fin 4 → Site (nn l) → Mat) (gf : E → ∀ l, Site (nn l) → GLN) (a₀ : E)
      (a₀' a₁' s₀ : ℕ → ℝ),
      (∀ l, U l |>.IsGaugeField) →
      (∀ l, l < nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        V l ν (img h (base l) l x) = moveC (U l) (A' l) ν (img h (base l) l x) ∧
        ‖Bf a₀ l ν (img h (base l) l x)‖ ≤ s₀ l ∧
        DifferentiableAt ℂ (fun a => Bf a l ν (img h (base l) l x)) a₀) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        (∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
          hs (((plaq (U l) μ' ν' z : GLN) : Mat) - 1) ≤ a₀' l) ∧
        (∀ ν z, BoxBond (img h (base l) l x) h ρ ν z → ‖A' l ν z‖ ≤ a₁' l)) →
      (∀ l, l < nl → 0 ≤ a₀' l ∧ 0 ≤ a₁' l ∧ a₀' l ≤ c ∧ a₁' l ≤ c ∧ 0 ≤ s₀ l ∧ s₀ l < c) →
      (∀ l, l < nl → ∀ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x → ∀ a,
        gf a (l + 1) (img h (base (l + 1)) (l + 1) x) =
          gf a l (img h (base l) l x) * siteFactor (V l) (Bf a l) (img h (base l) l x) h) →
      (∀ x, Lat (Lz h) 0 x → Rg h nl μ 0 x → DifferentiableAt ℂ (fun a => ((gf a 0 (img h (base 0) 0 x) : GLN) : Mat)) a₀) →
      ∀ l, l ≤ nl → ∀ x, Lat (Lz h) l x → Rg h nl μ l x →
        DifferentiableAt ℂ (fun a => ((gf a l (img h (base l) l x) : GLN) : Mat)) a₀ := by
  choose cs hcs hsd using fun ρ : Fin 4 => sExp_core_differentiableAt (N := N) h ρ
  set c := Finset.univ.inf' Finset.univ_nonempty cs
  have hc0 : 0 < c := (Finset.lt_inf'_iff _).2 fun ρ _ => hcs ρ
  have hcs' : ∀ ρ, c ≤ cs ρ := fun ρ => Finset.inf'_le _ (Finset.mem_univ ρ)
  refine ⟨c, hc0, ?_⟩
  intro nl μ nn _ hn base U V A' E _ _ Bf gf a₀ a₀' a₁' s₀ hU hVB hdat ha hg h0 l
  induction l with
  | zero => intro _; exact h0
  | succ l ih =>
    intro hl x hx hR
    have hll : l < nl := by omega
    have hn2 : 4 * h + 2 ≤ nn l := by have := hn l; omega
    obtain ⟨ha0, ha1, ha0c, ha1c, hs0, hsc⟩ := ha l hll
    obtain ⟨x', b, hx', r0, r1, hb⟩ := rg_end_img (base l) hl hx hR
    obtain ⟨hpl, hA⟩ := hdat l hll μ x' hx' r0 r1
    set y := img h (base l) l x'
    set W := moveC (U l) (A' l)
    set P := restrictBoxL (N := N) y h μ
    have hPB : ∀ B, P B = restrictF B (InBoxB y h μ) := fun B => rfl
    -- the site factor at `img x = ofs y (endW b)`
    have hVW : ∀ a, sExp (V l) (Bf a l) (ofs y (endW h μ b)) h = sExp W (P (Bf a l)) (ofs y (endW h μ b)) h :=
      fun a => by
        rw [sExp_local_V hn2 (Bf a l) fun ν z h1 h2 => by
          obtain ⟨x'', hx'', s0, s1, rfl⟩ := box_site (hn l) (base l) hx' r0 r1 (boxBond_of_end hn2 b h1 h2)
          exact (hVB l hll ν x'' hx'' s0 s1).1]
        rw [sExp_end_local hn2 W (Bf a l) b, ← hPB (Bf a l)]
    have hR' : DifferentiableAt ℂ (fun a => P (Bf a l)) a₀ := by
      refine differentiableAt_pi.2 fun ν => differentiableAt_pi.2 fun z => ?_
      simp only [hPB, restrictF]
      split_ifs with hbb
      · obtain ⟨x'', hx'', s0, s1, rfl⟩ := box_site (hn l) (base l) hx' r0 r1 hbb
        exact (hVB l hll ν x'' hx'' s0 s1).2.2
      · exact differentiableAt_const _
    have hRB : ‖P (Bf a₀ l)‖ ≤ s₀ l := by
      rw [hPB]
      refine norm_restrictF_box_le hs0 fun ν z hbb => ?_
      obtain ⟨x'', hx'', s0, s1, rfl⟩ := box_site (hn l) (base l) hx' r0 r1 hbb
      exact (hVB l hll ν x'' hx'' s0 s1).2.1
    have hPP : restrictF (P (Bf a₀ l)) (InBoxB y h μ) = P (Bf a₀ l) := by simp only [hPB, restrictF_restrictF]
    have hsdiff : DifferentiableAt ℂ (fun B => sExp W B (ofs y (endW h μ b)) h) (P (Bf a₀ l)) :=
      hsd μ (U l) (hU l) (hn l) y (a₀' l) (a₁' l) ha0 ha1 (ha0c.trans (hcs' μ)) (ha1c.trans (hcs' μ)) hpl (A' l)
        hA b (P (Bf a₀ l)) (by rw [hPP]; exact hRB.trans_lt (hsc.trans_le (hcs' μ)))
    have hS : DifferentiableAt ℂ (fun a => sExp (V l) (Bf a l) (img h (base l) l x) h) a₀ := by
      have e : (fun a => sExp (V l) (Bf a l) (img h (base l) l x) h) =
          (fun B => sExp W B (ofs y (endW h μ b)) h) ∘ (fun a => P (Bf a l)) := by
        funext a; simp only [Function.comp, hb, hVW a]
      rw [e]; exact hsdiff.comp a₀ hR'
    have hval : (fun a => ((gf a (l + 1) (img h (base (l + 1)) (l + 1) x) : GLN) : Mat)) =
        fun a => ((gf a l (img h (base l) l x) : GLN) : Mat) * exp (sExp (V l) (Bf a l) (img h (base l) l x) h) := by
      funext a
      rw [hg l hll x hx hR a, Units.val_mul, siteFactor_eq_sExp, expU_val]
    rw [hval]
    exact (ih hll.le x (lat_succ_le hx) (rg_mono hR)).mul ((exp_analytic _).differentiableAt.comp a₀ hS)


/-- **`prop:relative-average-order`(i), the holomorphy of the averages**: if `M^l(e^{ia_iA(a)}𝐔) = (e^{iB(a)_l}V_l)^{𝐠(a)_l}`
at a bond of the region (`order_H`) for every `a`, and the form at the bond and the gauge transformations at its ends
are holomorphic at `a₀` (`forms_differentiableAt`, `gauge_differentiableAt`), then so is the average. -/
theorem average_differentiableAt {n : ℕ} [NeZero n] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Wf : E → Config N n) (V : Config N n) (Bf : E → Fin 4 → Site n → Mat) (gf : E → Site n → GLN) (a₀ : E)
    {ρ : Fin 4} {z : Site n}
    (hW : ∀ a, Wf a ρ z = ((moveC V (Bf a)).gauge (gf a)) ρ z)
    (hB : DifferentiableAt ℂ (fun a => Bf a ρ z) a₀)
    (hg0 : DifferentiableAt ℂ (fun a => ((gf a z : GLN) : Mat)) a₀)
    (hg1 : DifferentiableAt ℂ (fun a => ((gf a (z + unit n ρ) : GLN) : Mat)) a₀) :
    DifferentiableAt ℂ (fun a => ((Wf a ρ z : GLN) : Mat)) a₀ := by
  have e : (fun a => ((Wf a ρ z : GLN) : Mat)) = fun a => ((gf a z : GLN) : Mat) *
      (exp (Complex.I • Bf a ρ z) * ((V ρ z : GLN) : Mat)) * (((gf a (z + unit n ρ))⁻¹ : GLN) : Mat) := by
    funext a
    rw [hW a, Config.gauge, moveC, Units.val_mul, Units.val_mul, Units.val_mul, expU_val]
  rw [e]
  exact (hg0.mul (((exp_analytic _).differentiableAt.comp a₀ (hB.const_smul Complex.I)).mul
    (differentiableAt_const _))).mul (inv_differentiableAt hg1)


/-- **`prop:relative-average-order`(i), the holomorphy of the forms in `(A', A)`**: for families over any complex normed
space of parameters, with backgrounds `V(a)_l = e^{iA'(a)_l}U_l` on the regions, `A'(a)_l` holomorphic and small at `a₀`
on the regions, `B(a)_{l+1} = (1/i) log 𝓜_{V(a)_l}(B(a)_l)`, and the values at level `0` holomorphic at `a₀`, the
values of the forms of every level are holomorphic at `a₀`, as long as the forms `B(a₀)_l` are smaller than `c`. -/
theorem forms_differentiableAt_pair (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U : ∀ l, Config N (nn l))
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (Vf : E → ∀ l, Config N (nn l)) (A'f Bf : E → ∀ l, Fin 4 → Site (nn l) → Mat) (a₀ : E) (a₀' s₀ : ℕ → ℝ),
      (∀ l, U l |>.IsGaugeField) →
      (∀ l, l < nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        (∀ a, Vf a l ν (img h (base l) l x) = moveC (U l) (A'f a l) ν (img h (base l) l x)) ∧
        ‖A'f a₀ l ν (img h (base l) l x)‖ ≤ s₀ l ∧ ‖Bf a₀ l ν (img h (base l) l x)‖ ≤ s₀ l ∧
        DifferentiableAt ℂ (fun a => A'f a l ν (img h (base l) l x)) a₀) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        ∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
          hs (((plaq (U l) μ' ν' z : GLN) : Mat) - 1) ≤ a₀' l) →
      (∀ l, l < nl → 0 ≤ a₀' l ∧ a₀' l ≤ c ∧ 0 ≤ s₀ l ∧ s₀ l < c) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        ∀ a, Bf a (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = relLog (Vf a l) (Bf a l) (img h (base l) l x) ρ h) →
      (∀ ν x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Lz h ^ 0 • Pi.single ν 1) →
        DifferentiableAt ℂ (fun a => Bf a 0 ν (img h (base 0) 0 x)) a₀) →
      ∀ l, l ≤ nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        DifferentiableAt ℂ (fun a => Bf a l ν (img h (base l) l x)) a₀ := by
  classical
  choose cd hcd hdiff using fun ρ : Fin 4 => relLog_core_pair_differentiableAt (N := N) h ρ
  set c := Finset.univ.inf' Finset.univ_nonempty cd
  have hc0 : 0 < c := (Finset.lt_inf'_iff _).2 fun ρ _ => hcd ρ
  have hcd' : ∀ ρ, c ≤ cd ρ := fun ρ => Finset.inf'_le _ (Finset.mem_univ ρ)
  refine ⟨c, hc0, ?_⟩
  intro nl μ nn _ hn base U E _ _ Vf A'f Bf a₀ a₀' s₀ hU hVB hdat ha hrel h0 l
  induction l with
  | zero => intro _; exact h0
  | succ l ih =>
    intro hl ρ x hx q0 q1
    have hll : l < nl := by omega
    have hn2 : 4 * h + 2 ≤ nn l := by have := hn l; omega
    obtain ⟨ha0, ha0c, hs0, hsc⟩ := ha l hll
    have hpl := hdat l hll ρ x hx q0 q1
    set y := img h (base l) l x
    set P := restrictBoxL (N := N) y h ρ
    have hPB : ∀ B, P B = restrictF B (InBoxB y h ρ) := fun B => rfl
    -- the background reads `A'(a)` on the box only
    have hloc : ∀ a, relLog (Vf a l) (Bf a l) y ρ h = relLog (moveC (U l) (P (A'f a l))) (P (Bf a l)) y ρ h :=
      fun a => by
        have hbx : ∀ ν z, (Bm y h z ∨ Bp y h ρ z) → (Bm y h (z + unit (nn l) ν) ∨ Bp y h ρ (z + unit (nn l) ν)) →
            Vf a l ν z = moveC (U l) (P (A'f a l)) ν z := fun ν z h1 h2 => by
          obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 ⟨h1, h2⟩
          rw [(hVB l hll ν x' hx' r0 r1).1 a]
          simp only [moveC, hPB, restrictF_box_apply _ ⟨h1, h2⟩]
        rw [congrFun (relLog_fun_local (y := y) (μ := ρ) (h := h) hn2 hbx) (Bf a l),
          relLog_box hn2 _ y ρ (Bf a l), ← hPB (Bf a l)]
    have hRA : DifferentiableAt ℂ (fun a => P (A'f a l)) a₀ := by
      refine differentiableAt_pi.2 fun ν => differentiableAt_pi.2 fun z => ?_
      simp only [hPB, restrictF]
      split_ifs with hb
      · obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 hb
        exact (hVB l hll ν x' hx' r0 r1).2.2.2
      · exact differentiableAt_const _
    have hRB : DifferentiableAt ℂ (fun a => P (Bf a l)) a₀ := by
      refine differentiableAt_pi.2 fun ν => differentiableAt_pi.2 fun z => ?_
      simp only [hPB, restrictF]
      split_ifs with hb
      · obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 hb
        exact ih hll.le ν x' hx' r0 r1
      · exact differentiableAt_const _
    have hsA : ‖restrictF (P (A'f a₀ l)) (InBoxB y h ρ)‖ < cd ρ := by
      rw [← hPB, show P (P (A'f a₀ l)) = P (A'f a₀ l) by simp only [hPB, restrictF_restrictF], hPB]
      refine lt_of_le_of_lt (norm_restrictF_box_le hs0 fun ν z hb => ?_) (hsc.trans_le (hcd' ρ))
      obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 hb
      exact (hVB l hll ν x' hx' r0 r1).2.1
    have hsB : ‖restrictF (P (Bf a₀ l)) (InBoxB y h ρ)‖ < cd ρ := by
      rw [← hPB, show P (P (Bf a₀ l)) = P (Bf a₀ l) by simp only [hPB, restrictF_restrictF], hPB]
      refine lt_of_le_of_lt (norm_restrictF_box_le hs0 fun ν z hb => ?_) (hsc.trans_le (hcd' ρ))
      obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 hb
      exact (hVB l hll ν x' hx' r0 r1).2.2.1
    have hd := hdiff ρ (U l) (hU l) (hn l) y (a₀' l) ha0 (ha0c.trans (hcd' ρ)) hpl (P (A'f a₀ l)) (P (Bf a₀ l))
      hsA hsB
    have hfun : (fun a => Bf a (l + 1) ρ (img h (base (l + 1)) (l + 1) x)) =
        (fun p : (Fin 4 → Site (nn l) → Mat) × (Fin 4 → Site (nn l) → Mat) => relLog (moveC (U l) p.1) p.2 y ρ h) ∘
          (fun a => (P (A'f a l), P (Bf a l))) := by
      funext a
      simp only [Function.comp, hrel l hll ρ x hx q0 q1 a]
      exact hloc a
    rw [hfun]
    exact hd.comp a₀ (hRA.prodMk hRB)


/-- The fluctuations `A'_l = (1/i) Log(V_lU_l⁻¹)` of the backgrounds are holomorphic wherever the backgrounds are and
`V_lU_l⁻¹` lies within `1` of `id` (the input of `forms_differentiableAt_pair`, with `average_differentiableAt` for the
backgrounds `V_l = M^l(e^{ia_iA'}U)`). -/
lemma logRatio_differentiableAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (Vf : E → GLN) (W : GLN)
    {a₀ : E} (hV : DifferentiableAt ℂ (fun a => ((Vf a : GLN) : Mat)) a₀)
    (h1 : ‖((Vf a₀ * W⁻¹ : GLN) : Mat) - 1‖ < 1) :
    DifferentiableAt ℂ (fun a => (1 / Complex.I) • LogM (((Vf a * W⁻¹ : GLN) : Mat))) a₀ := by
  have hm : DifferentiableAt ℂ (fun a => ((Vf a * W⁻¹ : GLN) : Mat)) a₀ := by
    simp only [Units.val_mul]
    exact hV.mul (differentiableAt_const _)
  have hcomp : DifferentiableAt ℂ ((LogM (N := N)) ∘ fun a => ((Vf a * W⁻¹ : GLN) : Mat)) a₀ :=
    DifferentiableAt.comp (g := LogM (N := N)) a₀ (analyticOnNhd_LogM (N := N) _ h1).differentiableAt hm
  exact (differentiableAt_const (1 / Complex.I)).smul hcomp


set_option maxHeartbeats 4000000 in
/-- **`prop:relative-average-order`(v), the Lipschitz continuity of `Q_n` in `a_jA'`**: for two backgrounds
`V^i_l = e^{iA'^i_l}U_l` of the levels with data at most `eL^{-(n-l)}` and `‖A'^1_l - A'^2_l‖_{∞,box} ≤ kL^{-(n-l)}`, the
linear parts `D^i_{l+1} = LQ(V^i_l)D^i_l` with a common `D_0`, `‖D_0‖ ≤ s₀`, satisfy `‖D^1_n - D^2_n‖ ≤ 2C₇kL^{n-1}s₀`:
`‖(Q_n(𝐔¹) - Q_n(𝐔²))A‖ ≤ (2C₇/L)k‖A‖_∞`, `k` the size of `a_j(A'^1_l - A'^2_l)` in the units of the last scale. -/
theorem order_v_lip (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C C₇ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 ≤ C₇ ∧ ∀ (nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U V₁ V₂ : ∀ l, Config N (nn l))
      (A₁ A₂ D₁ D₂ : ∀ l, Fin 4 → Site (nn l) → Mat) (a₀ a₁ : ℕ → ℝ) (e k s₀ : ℝ),
      (∀ l, U l |>.IsGaugeField) →
      (∀ l, l < nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        V₁ l ν (img h (base l) l x) = moveC (U l) (A₁ l) ν (img h (base l) l x) ∧
        V₂ l ν (img h (base l) l x) = moveC (U l) (A₂ l) ν (img h (base l) l x)) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        (∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
          hs (((plaq (U l) μ' ν' z : GLN) : Mat) - 1) ≤ a₀ l) ∧
        (∀ ν z, BoxBond (img h (base l) l x) h ρ ν z → ‖A₁ l ν z‖ ≤ a₁ l ∧ ‖A₂ l ν z‖ ≤ a₁ l ∧
          ‖A₁ l ν z - A₂ l ν z‖ ≤ k * ((((2 * h + 1 : ℕ) : ℝ)) ^ (nl - l))⁻¹)) →
      (∀ l, l < nl → 0 ≤ a₀ l ∧ 0 ≤ a₁ l ∧ a₀ l + a₁ l ≤ e * ((((2 * h + 1 : ℕ) : ℝ)) ^ (nl - l))⁻¹) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        D₁ (l + 1) ρ (img h (base (l + 1)) (l + 1) x) =
          ((2 * h + 1 : ℕ) : ℂ) • Qlin (V₁ l) (img h (base l) l x) ρ h (D₁ l) ∧
        D₂ (l + 1) ρ (img h (base (l + 1)) (l + 1) x) =
          ((2 * h + 1 : ℕ) : ℂ) • Qlin (V₂ l) (img h (base l) l x) ρ h (D₂ l)) →
      0 ≤ e → 0 ≤ k → 0 ≤ s₀ → e ≤ c → C * e ≤ 1 →
      (∀ ν x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Lz h ^ 0 • Pi.single ν 1) →
        D₁ 0 ν (img h (base 0) 0 x) = D₂ 0 ν (img h (base 0) 0 x) ∧ ‖D₂ 0 ν (img h (base 0) 0 x)‖ ≤ s₀) →
      ∀ ν x, Lat (Lz h) nl x → Rg h nl μ nl x → Rg h nl μ nl (x + Lz h ^ nl • Pi.single ν 1) →
        ‖D₁ nl ν (img h (base nl) nl x) - D₂ nl ν (img h (base nl) nl x)‖ ≤
          2 * C₇ * k * ((((2 * h + 1 : ℕ) : ℝ)) ^ nl / ((2 * h + 1 : ℕ) : ℝ)) * s₀ := by
  classical
  choose cl Cl hcl hCl hlin using fun ρ : Fin 4 => linear_bound (N := N) h ρ
  choose c7 C7 hc7 hC7 h7 using fun ρ : Fin 4 => relative_average_vii_box (N := N) h ρ
  set clm := Finset.univ.inf' Finset.univ_nonempty cl
  set c7m := Finset.univ.inf' Finset.univ_nonempty c7
  set Clm := Finset.univ.sup' Finset.univ_nonempty Cl
  set C7m := Finset.univ.sup' Finset.univ_nonempty C7
  have hclm : ∀ ρ, clm ≤ cl ρ := fun ρ => Finset.inf'_le _ (Finset.mem_univ ρ)
  have hc7m : ∀ ρ, c7m ≤ c7 ρ := fun ρ => Finset.inf'_le _ (Finset.mem_univ ρ)
  have hClm : ∀ ρ, Cl ρ ≤ Clm := fun ρ => Finset.le_sup' _ (Finset.mem_univ ρ)
  have hC7m : ∀ ρ, C7 ρ ≤ C7m := fun ρ => Finset.le_sup' _ (Finset.mem_univ ρ)
  have hclm0 : 0 < clm := (Finset.lt_inf'_iff _).2 fun ρ _ => hcl ρ
  have hc7m0 : 0 < c7m := (Finset.lt_inf'_iff _).2 fun ρ _ => hc7 ρ
  have hClm0 : 0 ≤ Clm := (hCl 0).trans (hClm 0)
  have hC7m0 : 0 ≤ C7m := (hC7 0).trans (hC7m 0)
  refine ⟨min clm c7m, Clm, C7m, lt_min hclm0 hc7m0, hClm0, hC7m0, ?_⟩
  intro nl μ nn _ hn base U V₁ V₂ A₁ A₂ D₁ D₂ a₀ a₁ e k s₀ hU hVV hdat ha hDD he hk hs₀ hec hCe h0
  have hcl' : min clm c7m ≤ clm := min_le_left _ _
  have hc7' : min clm c7m ≤ c7m := min_le_right _ _
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLr
  have hL3 : 3 ≤ Lr := by rw [hLr]; push_cast; have : (1 : ℝ) ≤ h := by exact_mod_cast hh
                          linarith
  have hL0 : 0 < Lr := by linarith
  have hp1 : ∀ m, (Lr ^ m)⁻¹ ≤ 1 := fun m => inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  -- the bounds of one step at a bond of the level `l + 1`
  have hone : ∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
      Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) → ∀ X : Fin 4 → Site (nn l) → Mat,
      ‖((2 * h + 1 : ℕ) : ℂ) • Qlin (V₁ l) (img h (base l) l x) ρ h X‖ ≤
        (Lr + Clm * (a₀ l + a₁ l)) * ‖restrictF X (InBoxB (img h (base l) l x) h ρ)‖ ∧
      ‖((2 * h + 1 : ℕ) : ℂ) • Qlin (V₂ l) (img h (base l) l x) ρ h X‖ ≤
        (Lr + Clm * (a₀ l + a₁ l)) * ‖restrictF X (InBoxB (img h (base l) l x) h ρ)‖ ∧
      ‖((2 * h + 1 : ℕ) : ℂ) • Qlin (V₁ l) (img h (base l) l x) ρ h X -
        ((2 * h + 1 : ℕ) : ℂ) • Qlin (V₂ l) (img h (base l) l x) ρ h X‖ ≤
        C7m * (k * (Lr ^ (nl - l))⁻¹) * ‖restrictF X (InBoxB (img h (base l) l x) h ρ)‖ := by
    intro l hl ρ x hx q0 q1 X
    have hn2 : 4 * h + 2 ≤ nn l := by have := hn l; omega
    obtain ⟨ha0, ha1, ha2⟩ := ha l hl
    have hae : a₀ l + a₁ l ≤ e := by have := hp1 (nl - l); nlinarith
    set y := img h (base l) l x
    have hbx : ∀ i : Fin 2, ∀ ν z, (Bm y h z ∨ Bp y h ρ z) →
        (Bm y h (z + unit (nn l) ν) ∨ Bp y h ρ (z + unit (nn l) ν)) →
        (if i = 0 then V₁ l else V₂ l) ν z = moveC (U l) (if i = 0 then A₁ l else A₂ l) ν z := fun i ν z h1 h2 => by
      obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 ⟨h1, h2⟩
      obtain ⟨e1, e2⟩ := hVV l hl ν x' hx' r0 r1
      fin_cases i
      · simpa using e1
      · simpa using e2
    have hQ1 : Qlin (V₁ l) y ρ h = Qlin (moveC (U l) (A₁ l)) y ρ h := by
      simp only [Qlin, relLog_fun_local (y := y) (μ := ρ) (h := h) hn2 (fun ν z h1 h2 => by
        simpa using hbx 0 ν z h1 h2)]
    have hQ2 : Qlin (V₂ l) y ρ h = Qlin (moveC (U l) (A₂ l)) y ρ h := by
      simp only [Qlin, relLog_fun_local (y := y) (μ := ρ) (h := h) hn2 (fun ν z h1 h2 => by
        simpa using hbx 1 ν z h1 h2)]
    obtain ⟨hpl, hA⟩ := hdat l hl ρ x hx q0 q1
    have ha0c : a₀ l ≤ e := by linarith
    have ha1c : a₁ l ≤ e := by linarith
    have hClC : Cl ρ * (a₀ l + a₁ l) ≤ Clm * (a₀ l + a₁ l) :=
      mul_le_mul_of_nonneg_right (hClm ρ) (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · rw [hQ1]
      refine (hlin ρ (U l) (hU l) (hn l) y (a₀ l) (a₁ l) ha0 ha1 (ha0c.trans ((hec.trans hcl').trans (hclm ρ)))
        (ha1c.trans ((hec.trans hcl').trans (hclm ρ))) hpl (A₁ l) (fun ν z hb => (hA ν z hb).1) X).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · rw [hQ2]
      refine (hlin ρ (U l) (hU l) (hn l) y (a₀ l) (a₁ l) ha0 ha1 (ha0c.trans ((hec.trans hcl').trans (hclm ρ)))
        (ha1c.trans ((hec.trans hcl').trans (hclm ρ))) hpl (A₂ l) (fun ν z hb => (hA ν z hb).2.1) X).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · rw [hQ1, hQ2]
      refine (h7 ρ (U l) (hU l) (hn l) y (a₀ l) (a₁ l) ha0 ha1 (ha0c.trans ((hec.trans hc7').trans (hc7m ρ)))
        (ha1c.trans ((hec.trans hc7').trans (hc7m ρ))) hpl (A₁ l) (A₂ l) (fun ν z hb => (hA ν z hb).1)
        (fun ν z hb => (hA ν z hb).2.1) X).trans ?_
      have hd : ‖restrictF (A₁ l - A₂ l) (InBoxB y h ρ)‖ ≤ k * (Lr ^ (nl - l))⁻¹ :=
        norm_restrictF_box_le (by have := hp1 (nl - l); positivity) fun ν z hb => by
          simpa only [Pi.sub_apply] using (hA ν z hb).2.2
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hC7m ρ) hd (norm_nonneg _) hC7m0) (norm_nonneg _)
  -- the growth of `D₂`: `‖D₂_l‖ ≤ 2Lˡs₀`
  set yv : ℕ → ℝ := fun l => if l < nl then Clm * (a₀ l + a₁ l) else 0 with hyv
  have hyv0 : ∀ l, 0 ≤ yv l := fun l => by
    simp only [hyv]; split_ifs with hl
    · obtain ⟨h1, h2, -⟩ := ha l hl; positivity
    · exact le_rfl
  set S : ℕ → ℝ := fun l => s₀ * ∏ m ∈ Finset.range l, (Lr + yv m) with hS
  have hS0 : ∀ l, 0 ≤ S l := fun l => mul_nonneg hs₀ (Finset.prod_nonneg fun m _ => by have := hyv0 m; positivity)
  have hDS : ∀ l, l ≤ nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
      ‖D₂ l ν (img h (base l) l x)‖ ≤ S l := by
    intro l
    induction l with
    | zero => intro _ ν x hx q0 q1; simpa [hS] using (h0 ν x hx q0 q1).2
    | succ l ih =>
      intro hl ρ x hx q0 q1
      have hll : l < nl := by omega
      have hR : ‖restrictF (D₂ l) (InBoxB (img h (base l) l x) h ρ)‖ ≤ S l := by
        refine norm_restrictF_box_le (hS0 l) fun ν z hb => ?_
        obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 hb
        exact ih hll.le ν x' hx' r0 r1
      obtain ⟨-, h2, -⟩ := hone l hll ρ x hx q0 q1 (D₂ l)
      rw [(hDD l hll ρ x hx q0 q1).2]
      have hyl : yv l = Clm * (a₀ l + a₁ l) := by simp only [hyv, if_pos hll]
      have hSl : S (l + 1) = (Lr + yv l) * S l := by simp only [hS, Finset.prod_range_succ]; ring
      rw [hSl, hyl]
      obtain ⟨ha0, ha1, -⟩ := ha l hll
      exact h2.trans (mul_le_mul_of_nonneg_left hR (by positivity))
  have hsum : ∑ l ∈ Finset.range nl, yv l ≤ Clm * e / 2 := by
    have hg := geom_partial hL3 nl nl le_rfl
    simp only [Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at hg
    calc ∑ l ∈ Finset.range nl, yv l ≤ ∑ l ∈ Finset.range nl, Clm * e * (Lr ^ (nl - l))⁻¹ :=
          Finset.sum_le_sum fun l hl => by
            have hl' := Finset.mem_range.1 hl
            simp only [hyv, if_pos hl']
            have := (ha l hl').2.2
            nlinarith [mul_le_mul_of_nonneg_left this hClm0]
      _ = Clm * e * ∑ l ∈ Finset.range nl, (Lr ^ (nl - l))⁻¹ := by rw [Finset.mul_sum]
      _ ≤ Clm * e * (1 / 2) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by ring
  have hS2 : ∀ l, l ≤ nl → S l ≤ 2 * Lr ^ l * s₀ := fun l hl => by
    have hprod := prod_le_exp hL0 zero_le_one yv hyv0 l
    simp only [one_mul] at hprod
    have hs : ∑ m ∈ Finset.range l, yv m ≤ ∑ m ∈ Finset.range nl, yv m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl) fun m _ _ => hyv0 m
    have hy0 : 0 ≤ (∑ m ∈ Finset.range l, yv m) / Lr := div_nonneg (Finset.sum_nonneg fun m _ => hyv0 m) hL0.le
    have hy1 : (∑ m ∈ Finset.range l, yv m) / Lr ≤ 1 / 2 := by
      rw [div_le_iff₀ hL0]; nlinarith
    have hexp := GroupMean.exp_small_le hy0 (hy1.trans (by norm_num))
    calc S l = s₀ * ∏ m ∈ Finset.range l, (Lr + yv m) := rfl
      _ ≤ s₀ * (Lr ^ l * 2) := mul_le_mul_of_nonneg_left
          (hprod.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) hs₀
      _ = 2 * Lr ^ l * s₀ := by ring
  -- the difference: `‖D₁_l - D₂_l‖ ≤ (4C₇k/L)Lˡσ_ls₀`
  set M := 4 * C7m * k / Lr with hM
  have hM0 : 0 ≤ M := by positivity
  have hMr : ∀ l, l ≤ nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
      ‖D₁ l ν (img h (base l) l x) - D₂ l ν (img h (base l) l x)‖ ≤
        M * Lr ^ l * (∑ m ∈ Finset.range l, (Lr ^ (nl - m))⁻¹) * s₀ := by
    intro l
    induction l with
    | zero => intro _ ν x hx q0 q1; rw [(h0 ν x hx q0 q1).1, sub_self, norm_zero]; simp
    | succ l ih =>
      intro hl ρ x hx q0 q1
      have hll : l < nl := by omega
      set ql := (Lr ^ (nl - l))⁻¹
      set σ := ∑ m ∈ Finset.range l, (Lr ^ (nl - m))⁻¹
      have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun m _ => by positivity
      have hσ12 : σ ≤ 1 / 2 := (geom_partial hL3 nl l hll.le).trans (by have := hp1 (nl - l); nlinarith)
      have hql0 : 0 ≤ ql := by positivity
      obtain ⟨ha0, ha1, ha2⟩ := ha l hll
      have hRr : ‖restrictF (D₁ l - D₂ l) (InBoxB (img h (base l) l x) h ρ)‖ ≤ M * Lr ^ l * σ * s₀ := by
        refine norm_restrictF_box_le (by positivity) fun ν z hb => ?_
        obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 hb
        simpa only [Pi.sub_apply] using ih hll.le ν x' hx' r0 r1
      have hR2 : ‖restrictF (D₂ l) (InBoxB (img h (base l) l x) h ρ)‖ ≤ 2 * Lr ^ l * s₀ := by
        refine norm_restrictF_box_le (by positivity) fun ν z hb => ?_
        obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 hb
        exact (hDS l hll.le ν x' hx' r0 r1).trans (hS2 l hll.le)
      obtain ⟨h1, -, -⟩ := hone l hll ρ x hx q0 q1 (D₁ l - D₂ l)
      obtain ⟨-, -, h3⟩ := hone l hll ρ x hx q0 q1 (D₂ l)
      rw [(hDD l hll ρ x hx q0 q1).1, (hDD l hll ρ x hx q0 q1).2]
      have heqn : ((2 * h + 1 : ℕ) : ℂ) • Qlin (V₁ l) (img h (base l) l x) ρ h (D₁ l) -
          ((2 * h + 1 : ℕ) : ℂ) • Qlin (V₂ l) (img h (base l) l x) ρ h (D₂ l) =
          ((2 * h + 1 : ℕ) : ℂ) • Qlin (V₁ l) (img h (base l) l x) ρ h (D₁ l - D₂ l) +
          (((2 * h + 1 : ℕ) : ℂ) • Qlin (V₁ l) (img h (base l) l x) ρ h (D₂ l) -
            ((2 * h + 1 : ℕ) : ℂ) • Qlin (V₂ l) (img h (base l) l x) ρ h (D₂ l)) := by
        rw [map_sub, smul_sub]; abel
      rw [heqn, Finset.sum_range_succ, pow_succ]
      have hae : a₀ l + a₁ l ≤ e * ql := ha2
      have hkey : Clm * (a₀ l + a₁ l) * (M * σ) ≤ 2 * C7m * k * ql := by
        calc Clm * (a₀ l + a₁ l) * (M * σ) ≤ Clm * (e * ql) * (M * (1 / 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hae hClm0) (mul_le_mul_of_nonneg_left hσ12 hM0)
                (mul_nonneg hM0 hσ0) (by positivity)
          _ = (Clm * e) * (2 * C7m * k * ql) / Lr := by rw [hM]; field_simp; ring
          _ ≤ 1 * (2 * C7m * k * ql) / Lr :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCe (by positivity)) hL0.le
          _ ≤ 2 * C7m * k * ql := by
              rw [one_mul, div_le_iff₀ hL0]
              nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC7m0 hk) hql0) (show (0 : ℝ) ≤ 2 by norm_num)]
      have hMLr : M * Lr = 4 * C7m * k := by rw [hM]; field_simp
      have hLl : 0 ≤ Lr ^ l := by positivity
      calc ‖((2 * h + 1 : ℕ) : ℂ) • Qlin (V₁ l) (img h (base l) l x) ρ h (D₁ l - D₂ l) +
            (((2 * h + 1 : ℕ) : ℂ) • Qlin (V₁ l) (img h (base l) l x) ρ h (D₂ l) -
              ((2 * h + 1 : ℕ) : ℂ) • Qlin (V₂ l) (img h (base l) l x) ρ h (D₂ l))‖
          ≤ (Lr + Clm * (a₀ l + a₁ l)) * (M * Lr ^ l * σ * s₀) + C7m * (k * ql) * (2 * Lr ^ l * s₀) :=
            (norm_add_le _ _).trans (add_le_add (h1.trans (mul_le_mul_of_nonneg_left hRr (by positivity)))
              (h3.trans (mul_le_mul_of_nonneg_left hR2 (by positivity))))
        _ = Lr ^ l * s₀ * (M * Lr * σ + Clm * (a₀ l + a₁ l) * (M * σ) + 2 * C7m * k * ql) := by ring
        _ ≤ Lr ^ l * s₀ * (M * Lr * σ + 4 * C7m * k * ql) := by
            have : 0 ≤ Lr ^ l * s₀ := by positivity
            nlinarith
        _ = M * (Lr ^ l * Lr) * (σ + ql) * s₀ := by rw [← hMLr]; ring
  intro ν x hx q0 q1
  refine (hMr nl le_rfl ν x hx q0 q1).trans ?_
  have hg := geom_partial hL3 nl nl le_rfl
  simp only [Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at hg
  calc M * Lr ^ nl * (∑ m ∈ Finset.range nl, (Lr ^ (nl - m))⁻¹) * s₀ ≤ M * Lr ^ nl * (1 / 2) * s₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity)) hs₀
    _ = 2 * C7m * k * (Lr ^ nl / Lr) * s₀ := by rw [hM]; field_simp; ring


/-- **(vii) for `Q'` at both ends of the bond, with the norm of `λ` over the block**:
`‖(Q'(e^{iaA'₁}U) - Q'(e^{iaA'₂}U))λ(c_±)‖ ≤ C‖a(A'₁ - A'₂)‖_{∞,box}‖λ‖_{∞,B(c_±)}`. -/
theorem blockAvg_step_lip (h : ℕ) (μ : Fin 4) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h + 4 ≤ n → ∀ (y : Site n)
        [DecidablePred (InBoxB y h μ)] (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
          hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
        ∀ A'₁ A'₂ : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h μ ρ z → ‖A'₁ ρ z‖ ≤ α₁) →
        (∀ ρ z, BoxBond y h μ ρ z → ‖A'₂ ρ z‖ ≤ α₁) →
        ∀ (b : Bool) (lam : Site n → Mat) (s : ℝ), 0 ≤ s → (∀ z, Bm (ofs y (endW h μ b)) h z → ‖lam z‖ ≤ s) →
          ‖blockAvg (moveC U A'₁) lam (ofs y (endW h μ b)) h - blockAvg (moveC U A'₂) lam (ofs y (endW h μ b)) h‖ ≤
            C * ‖restrictF (A'₁ - A'₂) (InBoxB y h μ)‖ * s := by
  obtain ⟨ci, hci, hpol⟩ := uniform_polydisc (N := N) h μ
  obtain ⟨r, C, hr, hC, hlip⟩ := uniform_blockAvg_lip (N := N) h μ
  set K := redK N h
  have hK4 : 4 ≤ K := four_le_redK N h
  have hKpos : 0 < K := by linarith
  set m := min ci r with hm
  have hm0 : 0 < m := lt_min hci hr
  set c := min (m / (2 * K)) (1 / (8 * K)) with hc_def
  have hc1 : c ≤ m / (2 * K) := min_le_left _ _
  have hc2 : c ≤ 1 / (8 * K) := min_le_right _ _
  refine ⟨c, 24 * C, by positivity, by positivity, ?_⟩
  intro n _ U hU hn y _ α₀ α₁ hα₀ hα₁ hα₀c hα₁c hplq A'₁ A'₂ hA₁ hA₂ b lam s hs0 hls
  classical
  obtain ⟨X₁, hX1c, -, hag₁, hl₁, hz₁⟩ := reduce_box_supp hU hn y μ hα₀ hα₁ hα₀c hα₁c hc2 hplq A'₁ hA₁
  obtain ⟨X₂, hX2c, -, hag₂, hl₂, hz₂⟩ := reduce_box_supp hU hn y μ hα₀ hα₁ hα₀c hα₁c hc2 hplq A'₂ hA₂
  have hKc : K * c ≤ m / 2 := by
    calc K * c ≤ K * (m / (2 * K)) := mul_le_mul_of_nonneg_left hc1 hKpos.le
      _ = m / 2 := by field_simp
  have hK8 : K * c ≤ 1 / 8 := by
    calc K * c ≤ K * (1 / (8 * K)) := mul_le_mul_of_nonneg_left hc2 hKpos.le
      _ = 1 / 8 := by field_simp
  have hmci : m ≤ ci := min_le_left _ _
  have hmr : m ≤ r := min_le_right _ _
  have hn2 : 4 * h + 2 ≤ n := by omega
  have hc8 : c ≤ 1 / 8 := hc2.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have hgood : ∀ X : Fin 4 → Site n → Mat, ‖X‖ ≤ K * c → GoodAt (UX (N := N) X) (ofs y (endW h μ b)) h :=
    fun X hX => by
      have hcond := hpol y X 0 (by linarith) (by rw [norm_zero]; exact hci)
      cases b
      · simpa only [endW, Bool.false_eq_true, ↓reduceIte, ofs_zero] using hcond.g0
      · exact hcond.g1
  have hu : ∀ z, ((uG U y h z : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := fun z => hol_unitary' U hU _
  rw [blockAvg_reduce_end hn b hag₁ hU (hgood X₁ hX1c), blockAvg_reduce_end hn b hag₂ hU (hgood X₂ hX2c),
    ← Ad_sub, SupportCont.opNorm_Ad_unitary (SupportCont.unitary_inv (hu _))]
  set z₀ := ofs y (endW h μ b)
  set lamR : Site n → Mat := fun z => if Bm z₀ h z then Ad (uG U y h z) (lam z) else 0 with hlamR
  have hR : ∀ V : Config N n, blockAvg V (fun z => Ad (uG U y h z) (lam z)) z₀ h = blockAvg V lamR z₀ h :=
    fun V => by
      simp only [blockAvg, hlamR]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [if_pos (bm_ofs hn2 (offP_inM h x))]
  have hlamRn : ‖lamR‖ ≤ s := (pi_norm_le_iff_of_nonneg hs0).2 fun z => by
    simp only [hlamR]
    split_ifs with hz
    · rw [SupportCont.opNorm_Ad_unitary (hu z)]; exact hls z hz
    · rw [norm_zero]; exact hs0
  rw [hR, hR]
  have hl := hlip z₀ lamR X₁ X₂ (by linarith) (by linarith)
  have hXl := X_lip hU y μ (fun ρ z hb => (hA₁ ρ z hb).trans (hα₁c.trans hc8))
    (fun ρ z hb => (hA₂ ρ z hb).trans (hα₁c.trans hc8)) (by linarith) (by linarith) hag₁ hag₂ hl₁ hl₂ hz₁ hz₂
  calc ‖blockAvg (UX (N := N) X₁) lamR z₀ h - blockAvg (UX (N := N) X₂) lamR z₀ h‖ ≤ C * ‖X₁ - X₂‖ * ‖lamR‖ := hl
    _ ≤ C * (24 * ‖restrictF (A'₁ - A'₂) (InBoxB y h μ)‖) * s :=
        mul_le_mul (mul_le_mul_of_nonneg_left hXl hC) hlamRn (norm_nonneg _) (by positivity)
    _ = 24 * C * ‖restrictF (A'₁ - A'₂) (InBoxB y h μ)‖ * s := by ring


set_option maxHeartbeats 4000000 in
/-- **`prop:relative-average-order`(v), the Lipschitz continuity of `Q'_n` in `a_jA'`**: for two backgrounds as in
`order_v_lip`, the block averages `λ^i_{l+1} = Q'(V^i_l)λ^i_l` with a common `λ_0`, `‖λ_0‖ ≤ s₀`, satisfy
`‖λ^1_n - λ^2_n‖ ≤ 2C'ks₀` at the sites of the last level: `‖(Q'_n(𝐔¹) - Q'_n(𝐔²))λ‖ ≤ 2C'k‖λ‖_∞`. -/
theorem order_v_lip_Q' (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C C' : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 ≤ C' ∧ ∀ (nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U V₁ V₂ : ∀ l, Config N (nn l))
      (A₁ A₂ : ∀ l, Fin 4 → Site (nn l) → Mat) (lam₁ lam₂ : ∀ l, Site (nn l) → Mat) (a₀ a₁ : ℕ → ℝ) (e k s₀ : ℝ),
      (∀ l, U l |>.IsGaugeField) →
      (∀ l, l < nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        V₁ l ν (img h (base l) l x) = moveC (U l) (A₁ l) ν (img h (base l) l x) ∧
        V₂ l ν (img h (base l) l x) = moveC (U l) (A₂ l) ν (img h (base l) l x)) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        (∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
          hs (((plaq (U l) μ' ν' z : GLN) : Mat) - 1) ≤ a₀ l) ∧
        (∀ ν z, BoxBond (img h (base l) l x) h ρ ν z → ‖A₁ l ν z‖ ≤ a₁ l ∧ ‖A₂ l ν z‖ ≤ a₁ l ∧
          ‖A₁ l ν z - A₂ l ν z‖ ≤ k * ((((2 * h + 1 : ℕ) : ℝ)) ^ (nl - l))⁻¹)) →
      (∀ l, l < nl → 0 ≤ a₀ l ∧ 0 ≤ a₁ l ∧ a₀ l + a₁ l ≤ e * ((((2 * h + 1 : ℕ) : ℝ)) ^ (nl - l))⁻¹) →
      (∀ l, l < nl → ∀ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        lam₁ (l + 1) (img h (base (l + 1)) (l + 1) x) = blockAvg (V₁ l) (lam₁ l) (img h (base l) l x) h ∧
        lam₂ (l + 1) (img h (base (l + 1)) (l + 1) x) = blockAvg (V₂ l) (lam₂ l) (img h (base l) l x) h) →
      0 ≤ e → 0 ≤ k → 0 ≤ s₀ → e ≤ c → C * e ≤ 1 →
      (∀ x, Lat (Lz h) 0 x → Rg h nl μ 0 x →
        lam₁ 0 (img h (base 0) 0 x) = lam₂ 0 (img h (base 0) 0 x) ∧ ‖lam₂ 0 (img h (base 0) 0 x)‖ ≤ s₀) →
      ∀ x, Lat (Lz h) nl x → Rg h nl μ nl x →
        ‖lam₁ nl (img h (base nl) nl x) - lam₂ nl (img h (base nl) nl x)‖ ≤ 2 * C' * k * s₀ := by
  classical
  choose cs Cs hcs hCs hstep using fun ρ : Fin 4 => blockAvg_step (N := N) h ρ
  choose cq Cq hcq hCq hlip using fun ρ : Fin 4 => blockAvg_step_lip (N := N) h ρ
  set csm := Finset.univ.inf' Finset.univ_nonempty cs
  set cqm := Finset.univ.inf' Finset.univ_nonempty cq
  set Csm := Finset.univ.sup' Finset.univ_nonempty Cs
  set Cqm := Finset.univ.sup' Finset.univ_nonempty Cq
  have hcsm : ∀ ρ, csm ≤ cs ρ := fun ρ => Finset.inf'_le _ (Finset.mem_univ ρ)
  have hcqm : ∀ ρ, cqm ≤ cq ρ := fun ρ => Finset.inf'_le _ (Finset.mem_univ ρ)
  have hCsm : ∀ ρ, Cs ρ ≤ Csm := fun ρ => Finset.le_sup' _ (Finset.mem_univ ρ)
  have hCqm : ∀ ρ, Cq ρ ≤ Cqm := fun ρ => Finset.le_sup' _ (Finset.mem_univ ρ)
  have hcsm0 : 0 < csm := (Finset.lt_inf'_iff _).2 fun ρ _ => hcs ρ
  have hcqm0 : 0 < cqm := (Finset.lt_inf'_iff _).2 fun ρ _ => hcq ρ
  have hCsm0 : 0 ≤ Csm := (hCs 0).trans (hCsm 0)
  have hCqm0 : 0 ≤ Cqm := (hCq 0).trans (hCqm 0)
  refine ⟨min csm cqm, Csm, Cqm, lt_min hcsm0 hcqm0, hCsm0, hCqm0, ?_⟩
  intro nl μ nn _ hn base U V₁ V₂ A₁ A₂ lam₁ lam₂ a₀ a₁ e k s₀ hU hVV hdat ha hrel he hk hs₀ hec hCe h0
  have hcs' : min csm cqm ≤ csm := min_le_left _ _
  have hcq' : min csm cqm ≤ cqm := min_le_right _ _
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLr
  have hL3 : 3 ≤ Lr := by rw [hLr]; push_cast; have : (1 : ℝ) ≤ h := by exact_mod_cast hh
                          linarith
  have hp1 : ∀ m, (Lr ^ m)⁻¹ ≤ 1 := fun m => inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  -- the reduction of a site of the level `l + 1` to an end of a bond, with the data of the two backgrounds
  have hsite : ∀ l, l < nl → ∀ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
      ∃ x' b, Lat (Lz h) (l + 1) x' ∧ Rg h nl μ (l + 1) x' ∧
        Rg h nl μ (l + 1) (x' + Lz h ^ (l + 1) • Pi.single μ 1) ∧
        img h (base l) l x = ofs (img h (base l) l x') (endW h μ b) := fun l hl x hx hR =>
    rg_end_img (base l) hl hx hR
  have hloc : ∀ l, l < nl → ∀ (x' : Fin 4 → ℤ) (b : Bool), Lat (Lz h) (l + 1) x' → Rg h nl μ (l + 1) x' →
      Rg h nl μ (l + 1) (x' + Lz h ^ (l + 1) • Pi.single μ 1) → ∀ lam : Site (nn l) → Mat,
      blockAvg (V₁ l) lam (ofs (img h (base l) l x') (endW h μ b)) h =
        blockAvg (moveC (U l) (A₁ l)) lam (ofs (img h (base l) l x') (endW h μ b)) h ∧
      blockAvg (V₂ l) lam (ofs (img h (base l) l x') (endW h μ b)) h =
        blockAvg (moveC (U l) (A₂ l)) lam (ofs (img h (base l) l x') (endW h μ b)) h := by
    intro l hl x' b hx' r0 r1 lam
    have hn2 : 4 * h + 2 ≤ nn l := by have := hn l; omega
    have hbb : ∀ ν z, Bm (ofs (img h (base l) l x') (endW h μ b)) h z →
        Bm (ofs (img h (base l) l x') (endW h μ b)) h (z + unit (nn l) ν) →
        V₁ l ν z = moveC (U l) (A₁ l) ν z ∧ V₂ l ν z = moveC (U l) (A₂ l) ν z := fun ν z h1 h2 => by
      obtain ⟨x'', hx'', s0, s1, rfl⟩ := box_site (hn l) (base l) hx' r0 r1 (boxBond_of_end hn2 b h1 h2)
      exact hVV l hl ν x'' hx'' s0 s1
    constructor
    · have ht := trans_local (V := V₁ l) (V' := moveC (U l) (A₁ l)) hn2
        (y := ofs (img h (base l) l x') (endW h μ b)) (h := h) fun ν z h1 h2 => (hbb ν z h1 h2).1
      simp only [blockAvg, ht]
    · have ht := trans_local (V := V₂ l) (V' := moveC (U l) (A₂ l)) hn2
        (y := ofs (img h (base l) l x') (endW h μ b)) (h := h) fun ν z h1 h2 => (hbb ν z h1 h2).2
      simp only [blockAvg, ht]
  -- the growth of `λ₂`: `‖λ₂_l‖ ≤ 2s₀`
  set yv : ℕ → ℝ := fun l => if l < nl then Csm * (a₀ l + a₁ l) else 0 with hyv
  have hyv0 : ∀ l, 0 ≤ yv l := fun l => by
    simp only [hyv]; split_ifs with hl
    · obtain ⟨h1, h2, -⟩ := ha l hl; positivity
    · exact le_rfl
  set S : ℕ → ℝ := fun l => s₀ * ∏ m ∈ Finset.range l, (1 + yv m) with hS
  have hS0 : ∀ l, 0 ≤ S l := fun l => mul_nonneg hs₀ (Finset.prod_nonneg fun m _ => by have := hyv0 m; positivity)
  have hlamS : ∀ l, l ≤ nl → ∀ x, Lat (Lz h) l x → Rg h nl μ l x → ‖lam₂ l (img h (base l) l x)‖ ≤ S l := by
    intro l
    induction l with
    | zero => intro _ x hx hR; simpa [hS] using (h0 x hx hR).2
    | succ l ih =>
      intro hl x hx hR
      have hll : l < nl := by omega
      have hn2 : 4 * h + 2 ≤ nn l := by have := hn l; omega
      obtain ⟨x', b, hx', r0, r1, hb⟩ := hsite l hll x hx hR
      obtain ⟨hpl, hA⟩ := hdat l hll μ x' hx' r0 r1
      obtain ⟨ha0, ha1, ha2⟩ := ha l hll
      have hae : a₀ l + a₁ l ≤ e := by have := hp1 (nl - l); nlinarith
      have hlb : ∀ z, Bm (ofs (img h (base l) l x') (endW h μ b)) h z → ‖lam₂ l z‖ ≤ S l := fun z hz => by
        obtain ⟨x'', hx'', s0, rfl⟩ := box_pt (base l) hx' r0 r1 (bmp_of_end hn2 b hz)
        exact ih hll.le x'' hx'' s0
      rw [(hrel l hll x hx hR).2, hb, (hloc l hll x' b hx' r0 r1 _).2]
      have hyl : yv l = Csm * (a₀ l + a₁ l) := by simp only [hyv, if_pos hll]
      have hSl : S (l + 1) = (1 + yv l) * S l := by simp only [hS, Finset.prod_range_succ]; ring
      rw [hSl, hyl]
      refine (hstep μ (U l) (hU l) (hn l) _ (a₀ l) (a₁ l) ha0 ha1
        ((by linarith : a₀ l ≤ e).trans ((hec.trans hcs').trans (hcsm μ)))
        ((by linarith : a₁ l ≤ e).trans ((hec.trans hcs').trans (hcsm μ))) hpl (A₂ l)
        (fun ν z hb => (hA ν z hb).2.1) b (lam₂ l) (S l) (hS0 l) hlb).trans ?_
      have : Cs μ * (a₀ l + a₁ l) ≤ Csm * (a₀ l + a₁ l) := mul_le_mul_of_nonneg_right (hCsm μ) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (hS0 l)
  have hsum : ∑ l ∈ Finset.range nl, yv l ≤ Csm * e / 2 := by
    have hg := geom_partial hL3 nl nl le_rfl
    simp only [Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at hg
    calc ∑ l ∈ Finset.range nl, yv l ≤ ∑ l ∈ Finset.range nl, Csm * e * (Lr ^ (nl - l))⁻¹ :=
          Finset.sum_le_sum fun l hl => by
            have hl' := Finset.mem_range.1 hl
            simp only [hyv, if_pos hl']
            have := (ha l hl').2.2
            nlinarith [mul_le_mul_of_nonneg_left this hCsm0]
      _ = Csm * e * ∑ l ∈ Finset.range nl, (Lr ^ (nl - l))⁻¹ := by rw [Finset.mul_sum]
      _ ≤ Csm * e * (1 / 2) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by ring
  have hS2 : ∀ l, l ≤ nl → S l ≤ 2 * s₀ := fun l hl => by
    have hprod := prod_le_exp one_pos zero_le_one yv hyv0 l
    simp only [one_mul, one_pow, div_one] at hprod
    have hs : ∑ m ∈ Finset.range l, yv m ≤ ∑ m ∈ Finset.range nl, yv m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl) fun m _ _ => hyv0 m
    have hy0 : 0 ≤ ∑ m ∈ Finset.range l, yv m := Finset.sum_nonneg fun m _ => hyv0 m
    have hy1 : ∑ m ∈ Finset.range l, yv m ≤ 1 / 2 := by nlinarith
    have hexp := GroupMean.exp_small_le hy0 (hy1.trans (by norm_num))
    calc S l = s₀ * ∏ m ∈ Finset.range l, (1 + yv m) := rfl
      _ ≤ s₀ * 2 := mul_le_mul_of_nonneg_left (hprod.trans (by linarith)) hs₀
      _ = 2 * s₀ := by ring
  -- the difference: `‖λ₁_l - λ₂_l‖ ≤ 4C'kσ_ls₀`
  set M := 4 * Cqm * k with hM
  have hM0 : 0 ≤ M := by positivity
  have hMr : ∀ l, l ≤ nl → ∀ x, Lat (Lz h) l x → Rg h nl μ l x →
      ‖lam₁ l (img h (base l) l x) - lam₂ l (img h (base l) l x)‖ ≤
        M * (∑ m ∈ Finset.range l, (Lr ^ (nl - m))⁻¹) * s₀ := by
    intro l
    induction l with
    | zero => intro _ x hx hR; rw [(h0 x hx hR).1, sub_self, norm_zero]; simp
    | succ l ih =>
      intro hl x hx hR
      have hll : l < nl := by omega
      have hn2 : 4 * h + 2 ≤ nn l := by have := hn l; omega
      set ql := (Lr ^ (nl - l))⁻¹
      set σ := ∑ m ∈ Finset.range l, (Lr ^ (nl - m))⁻¹
      have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun m _ => by positivity
      have hσ12 : σ ≤ 1 / 2 := (geom_partial hL3 nl l hll.le).trans (by have := hp1 (nl - l); nlinarith)
      have hql0 : 0 ≤ ql := by positivity
      obtain ⟨x', b, hx', r0, r1, hb⟩ := hsite l hll x hx hR
      obtain ⟨hpl, hA⟩ := hdat l hll μ x' hx' r0 r1
      obtain ⟨ha0, ha1, ha2⟩ := ha l hll
      have hae : a₀ l + a₁ l ≤ e := by have := hp1 (nl - l); nlinarith
      set z₀ := ofs (img h (base l) l x') (endW h μ b)
      have hlb1 : ∀ z, Bm z₀ h z → ‖(lam₁ l - lam₂ l) z‖ ≤ M * σ * s₀ := fun z hz => by
        obtain ⟨x'', hx'', s0, rfl⟩ := box_pt (base l) hx' r0 r1 (bmp_of_end hn2 b hz)
        simpa only [Pi.sub_apply] using ih hll.le x'' hx'' s0
      have hlb2 : ∀ z, Bm z₀ h z → ‖lam₂ l z‖ ≤ 2 * s₀ := fun z hz => by
        obtain ⟨x'', hx'', s0, rfl⟩ := box_pt (base l) hx' r0 r1 (bmp_of_end hn2 b hz)
        exact (hlamS l hll.le x'' hx'' s0).trans (hS2 l hll.le)
      obtain ⟨e1, e2⟩ := hloc l hll x' b hx' r0 r1 (lam₁ l)
      obtain ⟨-, e3⟩ := hloc l hll x' b hx' r0 r1 (lam₂ l)
      obtain ⟨e4, -⟩ := hloc l hll x' b hx' r0 r1 (lam₂ l)
      rw [(hrel l hll x hx hR).1, (hrel l hll x hx hR).2, hb, e1, e3]
      -- `Q'(𝐔¹)λ₁ - Q'(𝐔²)λ₂ = Q'(𝐔¹)(λ₁ - λ₂) + (Q'(𝐔¹) - Q'(𝐔²))λ₂`
      have hlinb : blockAvg (moveC (U l) (A₁ l)) (lam₁ l) z₀ h - blockAvg (moveC (U l) (A₂ l)) (lam₂ l) z₀ h =
          blockAvg (moveC (U l) (A₁ l)) (lam₁ l - lam₂ l) z₀ h +
            (blockAvg (moveC (U l) (A₁ l)) (lam₂ l) z₀ h - blockAvg (moveC (U l) (A₂ l)) (lam₂ l) z₀ h) := by
        simp only [blockAvg, Pi.sub_apply, Ad_sub, Finset.sum_sub_distrib, smul_sub]
        abel
      rw [hlinb]
      have hs1 := hstep μ (U l) (hU l) (hn l) _ (a₀ l) (a₁ l) ha0 ha1
        ((by linarith : a₀ l ≤ e).trans ((hec.trans hcs').trans (hcsm μ)))
        ((by linarith : a₁ l ≤ e).trans ((hec.trans hcs').trans (hcsm μ))) hpl (A₁ l)
        (fun ν z hb => (hA ν z hb).1) b (lam₁ l - lam₂ l) (M * σ * s₀) (by positivity) hlb1
      have hs2 := hlip μ (U l) (hU l) (hn l) _ (a₀ l) (a₁ l) ha0 ha1
        ((by linarith : a₀ l ≤ e).trans ((hec.trans hcq').trans (hcqm μ)))
        ((by linarith : a₁ l ≤ e).trans ((hec.trans hcq').trans (hcqm μ))) hpl (A₁ l) (A₂ l)
        (fun ν z hb => (hA ν z hb).1) (fun ν z hb => (hA ν z hb).2.1) b (lam₂ l) (2 * s₀) (by positivity) hlb2
      have hd : ‖restrictF (A₁ l - A₂ l) (InBoxB (img h (base l) l x') h μ)‖ ≤ k * ql :=
        norm_restrictF_box_le (by positivity) fun ν z hb => by
          simpa only [Pi.sub_apply] using (hA ν z hb).2.2
      rw [Finset.sum_range_succ]
      have hkey : Csm * (a₀ l + a₁ l) * (M * σ) ≤ 2 * Cqm * k * ql := by
        calc Csm * (a₀ l + a₁ l) * (M * σ) ≤ Csm * (e * ql) * (M * (1 / 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left ha2 hCsm0) (mul_le_mul_of_nonneg_left hσ12 hM0)
                (mul_nonneg hM0 hσ0) (by positivity)
          _ = (Csm * e) * (2 * Cqm * k * ql) := by rw [hM]; ring
          _ ≤ 1 * (2 * Cqm * k * ql) := mul_le_mul_of_nonneg_right hCe (by positivity)
          _ = 2 * Cqm * k * ql := one_mul _
      have hCsC : Cs μ * (a₀ l + a₁ l) ≤ Csm * (a₀ l + a₁ l) := mul_le_mul_of_nonneg_right (hCsm μ) (by positivity)
      have hCqC : Cq μ * ‖restrictF (A₁ l - A₂ l) (InBoxB (img h (base l) l x') h μ)‖ ≤ Cqm * (k * ql) :=
        mul_le_mul (hCqm μ) hd (norm_nonneg _) hCqm0
      calc ‖blockAvg (moveC (U l) (A₁ l)) (lam₁ l - lam₂ l) z₀ h +
            (blockAvg (moveC (U l) (A₁ l)) (lam₂ l) z₀ h - blockAvg (moveC (U l) (A₂ l)) (lam₂ l) z₀ h)‖
          ≤ (1 + Csm * (a₀ l + a₁ l)) * (M * σ * s₀) + Cqm * (k * ql) * (2 * s₀) :=
            (norm_add_le _ _).trans (add_le_add (hs1.trans (mul_le_mul_of_nonneg_right (by linarith)
              (by positivity))) (hs2.trans (mul_le_mul_of_nonneg_right hCqC (by positivity))))
        _ = s₀ * (M * σ + Csm * (a₀ l + a₁ l) * (M * σ) + 2 * Cqm * k * ql) := by ring
        _ ≤ s₀ * (M * σ + M * ql) := by
            have : 2 * Cqm * k * ql + 2 * Cqm * k * ql = M * ql := by rw [hM]; ring
            nlinarith
        _ = M * (σ + ql) * s₀ := by ring
  intro x hx hR
  refine (hMr nl le_rfl x hx hR).trans ?_
  have hg := geom_partial hL3 nl nl le_rfl
  simp only [Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at hg
  calc M * (∑ m ∈ Finset.range nl, (Lr ^ (nl - m))⁻¹) * s₀ ≤ M * (1 / 2) * s₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hM0) hs₀
    _ = 2 * Cqm * k * s₀ := by rw [hM]; ring


/-- **Cauchy's estimate as a Lipschitz bound**: a map holomorphic on the ball of radius `R` and bounded by `K` there is
Lipschitz continuous with the constant `2K/R` on the ball of radius `R/2` (the step from the holomorphy and the bounds of
the backgrounds `A'_l` in `A'` to the hypothesis `‖A'^1_l - A'^2_l‖ ≤ kL^{-(n-l)}` of `order_v_lip`). -/
theorem lip_half_ball {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {f : E → F} {R K : ℝ} (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hK : ∀ y ∈ ball (0 : E) R, ‖f y‖ ≤ K) {x y : E} (hx : ‖x‖ ≤ R / 2) (hy : ‖y‖ ≤ R / 2) :
    ‖f x - f y‖ ≤ 2 * K / R * ‖x - y‖ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (mem_ball_self hR))
  have hsub : closedBall (0 : E) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have hder : ∀ z ∈ closedBall (0 : E) (R / 2), ‖fderiv ℂ f z‖ ≤ 2 * K / R := fun z hz => by
    have hzb := hsub hz
    rw [mem_closedBall, dist_zero_right] at hz
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have := SchwarzCauchy.cauchy_fderiv hf hK hzb v
    rw [sub_zero] at this
    calc _ ≤ K * ‖v‖ / (R - ‖z‖) := this
      _ ≤ 2 * K / R * ‖v‖ := by
          rw [div_le_iff₀ (by linarith)]
          have e : 2 * K / R * ‖v‖ * (R - ‖z‖) = K * ‖v‖ * (2 * (R - ‖z‖) / R) := by field_simp
          rw [e]
          have : 1 ≤ 2 * (R - ‖z‖) / R := by rw [le_div_iff₀ hR]; linarith
          nlinarith [mul_nonneg hK0 (norm_nonneg v)]
  exact (convex_closedBall (0 : E) (R / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => hf.differentiableAt (isOpen_ball.mem_nhds (hsub hz))) hder
    (by rw [mem_closedBall, dist_zero_right]; exact hy) (by rw [mem_closedBall, dist_zero_right]; exact hx)

end RelativeAverage
end CoreLean

end
