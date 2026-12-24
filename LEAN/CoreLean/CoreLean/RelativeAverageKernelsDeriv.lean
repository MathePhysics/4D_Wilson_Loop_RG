/-
`lem:average-kernels` of BALABAN_CORE.tex, continued: the derivatives of the forms of the levels.

Part 3 of the declarations of `RelativeAverageKernels`, which imports all parts; the parts are a linear chain in the
original order.
-/
module

public import CoreLean.RelativeAverageKernelsRemainder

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

/-! ### The derivatives of the forms of the levels -/

/-- **`B ↦ (1/i) log 𝓜_𝐔(B)(c)` is holomorphic near small `B`** for the core's `𝐔`: near `B₀` with
`‖B₀‖_{∞,box} < c` it equals `B ↦ (1/i) log 𝓜_{𝐔_X}(Ad_u B|_{box})(c)` in the axial gauge. -/
theorem relLog_core_differentiableAt (h : ℕ) (μ : Fin 4) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h + 4 ≤ n → ∀ (y : Site n)
        [DecidablePred (InBoxB y h μ)] (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
          hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
        ∀ A' : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h μ ρ z → ‖A' ρ z‖ ≤ α₁) →
        ∀ B₀ : Fin 4 → Site n → Mat, ‖restrictF B₀ (InBoxB y h μ)‖ < c →
          DifferentiableAt ℂ (fun B => relLog (moveC U A') B y μ h) B₀ := by
  obtain ⟨ci, hci, hpol⟩ := uniform_polydisc (N := N) h μ
  set K := redK N h
  have hK4 : 4 ≤ K := four_le_redK N h
  have hKpos : 0 < K := by linarith
  set c := min (min (ci / (2 * K)) (1 / (8 * K))) ci with hc_def
  have hc1 : c ≤ ci / (2 * K) := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ 1 / (8 * K) := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ ci := min_le_right _ _
  refine ⟨c, lt_min (lt_min (by positivity) (by positivity)) hci, ?_⟩
  intro n _ U hU hn y _ α₀ α₁ hα₀ hα₁ hα₀c hα₁c hplq A' hA B₀ hB₀
  have hn2 : 4 * h + 2 ≤ n := by omega
  obtain ⟨X, hXc, -, hag, -, -⟩ := reduce_box_supp hU hn y μ hα₀ hα₁ hα₀c hα₁c hc2 hplq A' hA
  have hKc : K * c ≤ ci / 2 := by
    calc K * c ≤ K * (ci / (2 * K)) := mul_le_mul_of_nonneg_left hc1 hKpos.le
      _ = ci / 2 := by field_simp
  have hXci : ‖X‖ < ci := by linarith
  set u := uG U y h
  have hu : ∀ z, ((u z : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := fun z => hol_unitary' U hU _
  set P := restrictBoxL (N := N) y h μ
  set g : (Fin 4 → Site n → Mat) → Mat := fun B => relLog (UX (N := N) X) (AdFL u (P B)) y μ h with hg
  have hPB : ∀ B, P B = restrictF B (InBoxB y h μ) := fun B => rfl
  have hAdF : ∀ B, AdFL u B = AdF u B := fun B => rfl
  -- `g` is differentiable at `B₀`
  have hcond0 : Cond (N := N) y μ h (X, AdFL u (P B₀)) :=
    hpol y X _ hXci (by rw [hAdF, hPB, norm_AdF_unitary hu]; linarith)
  have hgd : DifferentiableAt ℂ g B₀ := by
    have hd := relLog_pair_differentiableAt hcond0
    have hlin : DifferentiableAt ℂ (fun B : Fin 4 → Site n → Mat => ((X, AdFL u (P B)) : PairSp N n)) B₀ :=
      (differentiableAt_const X).prodMk ((AdFL u).comp P).differentiableAt
    exact DifferentiableAt.comp (f := fun B : Fin 4 → Site n → Mat => ((X, AdFL u (P B)) : PairSp N n)) B₀ hd hlin
  -- `relLog 𝐔 = g` near `B₀`
  have hopen : IsOpen {B : Fin 4 → Site n → Mat | ‖P B‖ < ci} :=
    isOpen_lt (continuous_norm.comp P.continuous) continuous_const
  have hev : (fun B => relLog (moveC U A') B y μ h) =ᶠ[𝓝 B₀] g := by
    filter_upwards [hopen.mem_nhds (show ‖P B₀‖ < ci by rw [hPB]; linarith)] with B hB
    rw [relLog_box hn2 (moveC U A') y μ B]
    have hc := hpol y X (AdF u (restrictF B (InBoxB y h μ))) hXci (by rw [norm_AdF_unitary hu, ← hPB]; exact hB)
    rw [relLog_reduce hU hn hag _ hc]
    rfl
  exact (hev.differentiableAt_iff).2 hgd


/-- **The derivatives of the forms of the levels** (the chain rule behind `δ^{(l+1)} = Q^{(l)}δ^{(l)} + Y_l` in the
proof of `lem:remainder-kernel`): for a family `s ↦ B(s)` of forms with `B(s)_{l+1} = (1/i) log 𝓜_{V_l}(B(s)_l)` on the
regions, whose values at level `0` have the derivatives `δ_0` at `s = 0`, the forms `δ_{l+1} = LQ(V_l)δ_l +
C'(V_l; B(0)_l)δ_l` are the derivatives `d/ds B(s)_l` at `s = 0` on the region of every level, as long as the forms
`B(0)_l` are smaller than `c` on the regions. -/
theorem forms_hasDerivAt (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U V : ∀ l, Config N (nn l))
      (A' δ : ∀ l, Fin 4 → Site (nn l) → Mat) (Bf : ℂ → ∀ l, Fin 4 → Site (nn l) → Mat) (a₀ a₁ s₀ : ℕ → ℝ),
      (∀ l, U l |>.IsGaugeField) →
      (∀ l, l < nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        V l ν (img h (base l) l x) = moveC (U l) (A' l) ν (img h (base l) l x) ∧
        ‖Bf 0 l ν (img h (base l) l x)‖ ≤ s₀ l) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        (∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
          hs (((plaq (U l) μ' ν' z : GLN) : Mat) - 1) ≤ a₀ l) ∧
        (∀ ν z, BoxBond (img h (base l) l x) h ρ ν z → ‖A' l ν z‖ ≤ a₁ l)) →
      (∀ l, l < nl → 0 ≤ a₀ l ∧ 0 ≤ a₁ l ∧ a₀ l ≤ c ∧ a₁ l ≤ c ∧ 0 ≤ s₀ l ∧ s₀ l < c) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        (∀ s, Bf s (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = relLog (V l) (Bf s l) (img h (base l) l x) ρ h) ∧
        δ (l + 1) ρ (img h (base (l + 1)) (l + 1) x) =
          ((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (δ l) +
            fderiv ℂ (fun B' => Crem (V l) B' (img h (base l) l x) ρ h) (Bf 0 l) (δ l)) →
      (∀ ν x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Lz h ^ 0 • Pi.single ν 1) →
        HasDerivAt (fun s => Bf s 0 ν (img h (base 0) 0 x)) (δ 0 ν (img h (base 0) 0 x)) 0) →
      ∀ l, l ≤ nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        HasDerivAt (fun s => Bf s l ν (img h (base l) l x)) (δ l ν (img h (base l) l x)) 0 := by
  classical
  choose cd hcd hdiff using fun ρ : Fin 4 => relLog_core_differentiableAt (N := N) h ρ
  choose ci hci hpol using fun ρ : Fin 4 => uniform_polydisc (N := N) h ρ
  set c := min (Finset.univ.inf' Finset.univ_nonempty cd)
    (min (Finset.univ.inf' Finset.univ_nonempty fun ρ => ci ρ / (2 * redK N h))
      (1 / (8 * redK N h))) with hc_def
  have hKpos : 0 < redK N h := by linarith [four_le_redK N h]
  have hc0 : 0 < c := lt_min ((Finset.lt_inf'_iff _).2 fun ρ _ => hcd ρ)
    (lt_min ((Finset.lt_inf'_iff _).2 fun ρ _ => by have := hci ρ; positivity) (by positivity))
  have hcd' : ∀ ρ, c ≤ cd ρ := fun ρ => (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ ρ))
  have hci' : ∀ ρ, c ≤ ci ρ / (2 * redK N h) := fun ρ =>
    ((min_le_right _ _).trans (min_le_left _ _)).trans (Finset.inf'_le (fun ρ => ci ρ / (2 * redK N h))
      (Finset.mem_univ ρ))
  have hc8 : c ≤ 1 / (8 * redK N h) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc0, ?_⟩
  intro nl μ nn _ hn base U V A' δ Bf a₀ a₁ s₀ hU hVB hdat ha hrel h0 l
  induction l with
  | zero => intro _; exact h0
  | succ l ih =>
    intro hl ρ x hx q0 q1
    have hll : l < nl := by omega
    have hn2 : 4 * h + 2 ≤ nn l := by have := hn l; omega
    obtain ⟨ha0, ha1, ha0c, ha1c, hs0, hsc⟩ := ha l hll
    obtain ⟨hpl, hA⟩ := hdat l hll ρ x hx q0 q1
    obtain ⟨hBs, hδ⟩ := hrel l hll ρ x hx q0 q1
    set y := img h (base l) l x
    set W := moveC (U l) (A' l)
    have hbx : ∀ ν z, (Bm y h z ∨ Bp y h ρ z) → (Bm y h (z + unit (nn l) ν) ∨ Bp y h ρ (z + unit (nn l) ν)) →
        V l ν z = W ν z := fun ν z h1 h2 => by
      obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 ⟨h1, h2⟩
      exact (hVB l hll ν x' hx' r0 r1).1
    have hf := relLog_fun_local (y := y) (μ := ρ) (h := h) hn2 hbx
    have hQ : Qlin (V l) y ρ h = Qlin W y ρ h := by simp only [Qlin, hf]
    have hCf : (fun B' => Crem (V l) B' y ρ h) = (fun B' => Crem W B' y ρ h) := by
      funext B'
      simp only [Crem, hQ]
      rw [congrFun hf B']
    set P := restrictBoxL (N := N) y h ρ
    have hPB : ∀ B, P B = restrictF B (InBoxB y h ρ) := fun B => rfl
    -- the restricted family has the restricted derivative
    have hR : HasDerivAt (fun s => P (Bf s l)) (P (δ l)) 0 := by
      refine hasDerivAt_pi.2 fun ν => hasDerivAt_pi.2 fun z => ?_
      simp only [hPB, restrictF]
      split_ifs with hb
      · obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 hb
        exact ih hll.le ν x' hx' r0 r1
      · exact hasDerivAt_const _ _
    -- the size of `B(0)_l` on the box
    have hRB : ‖P (Bf 0 l)‖ ≤ s₀ l := by
      rw [hPB]
      refine norm_restrictF_box_le hs0 fun ν z hb => ?_
      obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 hb
      exact (hVB l hll ν x' hx' r0 r1).2
    have hPP : P (P (Bf 0 l)) = P (Bf 0 l) := by simp only [hPB, restrictF_restrictF]
    have hd : DifferentiableAt ℂ (fun B => relLog W B y ρ h) (P (Bf 0 l)) :=
      hdiff ρ (U l) (hU l) (hn l) y (a₀ l) (a₁ l) ha0 ha1 (ha0c.trans (hcd' ρ)) (ha1c.trans (hcd' ρ)) hpl (A' l) hA
        (P (Bf 0 l)) (by rw [← hPB, hPP]; exact hRB.trans_lt (hsc.trans_le (hcd' ρ)))
    -- the chain rule
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hR
    have hfun : (fun s => Bf s (l + 1) ρ (img h (base (l + 1)) (l + 1) x)) =
        (fun B => relLog W B y ρ h) ∘ (fun s => P (Bf s l)) := by
      funext s
      simp only [Function.comp, hBs s]
      rw [congrFun hf (Bf s l), relLog_box hn2 W y ρ (Bf s l), ← hPB (Bf s l)]
    rw [hfun]
    refine hcomp.congr_deriv ?_
    -- the derivative: `fderiv relLog (P B)(P δ) = LQ(V_l)δ + C'(V_l; B)δ`
    obtain ⟨X, hXc, -, hag, -, -⟩ := reduce_box_supp (hU l) (hn l) y ρ ha0 ha1 ha0c ha1c hc8 hpl (A' l) hA
    have hXci : ‖X‖ < ci ρ := by
      have h1 := hci' ρ
      have h2 : redK N h * c ≤ ci ρ / 2 := by
        calc redK N h * c ≤ redK N h * (ci ρ / (2 * redK N h)) := mul_le_mul_of_nonneg_left h1 hKpos.le
          _ = ci ρ / 2 := by field_simp
      have := hci ρ
      linarith
    have hQr : ∀ B, Qlin W y ρ h B = Qlin W y ρ h (P B) := fun B =>
      Qlin_restrict (hU l) (hn l) hag (hci ρ) (hpol ρ y) hXci B
    have hCrem_eq : (fun B => Crem W B y ρ h) = (fun B => Crem W B y ρ h) ∘ P := by
      funext B
      simp only [Function.comp, Crem]
      rw [relLog_box hn2 W y ρ B, hQr B, ← hPB B]
    have hCd : DifferentiableAt ℂ (fun B => Crem W B y ρ h) (P (Bf 0 l)) := by
      have e : (fun B => Crem W B y ρ h) = fun B => relLog W B y ρ h - (((2 * h + 1 : ℕ) : ℂ) • Qlin W y ρ h) B := by
        funext B; rfl
      rw [e]; exact hd.sub (ContinuousLinearMap.differentiableAt _)
    have hsplit : fderiv ℂ (fun B => relLog W B y ρ h) (P (Bf 0 l)) =
        (((2 * h + 1 : ℕ) : ℂ) • Qlin W y ρ h) + fderiv ℂ (fun B => Crem W B y ρ h) (P (Bf 0 l)) := by
      have e : (fun B => relLog W B y ρ h) = fun B => (((2 * h + 1 : ℕ) : ℂ) • Qlin W y ρ h) B + Crem W B y ρ h := by
        funext B; rw [linear_part]; rfl
      rw [e]
      exact ((((2 * h + 1 : ℕ) : ℂ) • Qlin W y ρ h).hasFDerivAt.add hCd.hasFDerivAt).fderiv
    have hCcomp : fderiv ℂ (fun B => Crem W B y ρ h) (Bf 0 l) =
        (fderiv ℂ (fun B => Crem W B y ρ h) (P (Bf 0 l))).comp P := by
      conv_lhs => rw [hCrem_eq]
      rw [fderiv_comp (Bf 0 l) hCd P.differentiableAt, ContinuousLinearMap.fderiv]
    rw [hδ, hQ, hCf, hsplit, ContinuousLinearMap.add_apply, hCcomp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, ← hQr (δ l)]


/-- **`prop:relative-average-order`(i), the holomorphy of the forms in `A`**: for a family `a ↦ B(a)` of the forms of
the levels, over any complex normed space of parameters, with `B(a)_{l+1} = (1/i) log 𝓜_{V_l}(B(a)_l)` on the regions
and the values at level `0` complex differentiable at `a₀`, the values of every level are complex differentiable at
`a₀`, as long as the forms `B(a₀)_l` are smaller than `c` on the regions. -/
theorem forms_differentiableAt (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U V : ∀ l, Config N (nn l))
      (A' : ∀ l, Fin 4 → Site (nn l) → Mat) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (Bf : E → ∀ l, Fin 4 → Site (nn l) → Mat) (a₀ : E) (a₀' a₁' s₀ : ℕ → ℝ),
      (∀ l, U l |>.IsGaugeField) →
      (∀ l, l < nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        V l ν (img h (base l) l x) = moveC (U l) (A' l) ν (img h (base l) l x) ∧
        ‖Bf a₀ l ν (img h (base l) l x)‖ ≤ s₀ l) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        (∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
          hs (((plaq (U l) μ' ν' z : GLN) : Mat) - 1) ≤ a₀' l) ∧
        (∀ ν z, BoxBond (img h (base l) l x) h ρ ν z → ‖A' l ν z‖ ≤ a₁' l)) →
      (∀ l, l < nl → 0 ≤ a₀' l ∧ 0 ≤ a₁' l ∧ a₀' l ≤ c ∧ a₁' l ≤ c ∧ 0 ≤ s₀ l ∧ s₀ l < c) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        ∀ a, Bf a (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = relLog (V l) (Bf a l) (img h (base l) l x) ρ h) →
      (∀ ν x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Lz h ^ 0 • Pi.single ν 1) →
        DifferentiableAt ℂ (fun a => Bf a 0 ν (img h (base 0) 0 x)) a₀) →
      ∀ l, l ≤ nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        DifferentiableAt ℂ (fun a => Bf a l ν (img h (base l) l x)) a₀ := by
  classical
  choose cd hcd hdiff using fun ρ : Fin 4 => relLog_core_differentiableAt (N := N) h ρ
  set c := Finset.univ.inf' Finset.univ_nonempty cd
  have hc0 : 0 < c := (Finset.lt_inf'_iff _).2 fun ρ _ => hcd ρ
  have hcd' : ∀ ρ, c ≤ cd ρ := fun ρ => Finset.inf'_le _ (Finset.mem_univ ρ)
  refine ⟨c, hc0, ?_⟩
  intro nl μ nn _ hn base U V A' E _ _ Bf a₀ a₀' a₁' s₀ hU hVB hdat ha hrel h0 l
  induction l with
  | zero => intro _; exact h0
  | succ l ih =>
    intro hl ρ x hx q0 q1
    have hll : l < nl := by omega
    have hn2 : 4 * h + 2 ≤ nn l := by have := hn l; omega
    obtain ⟨ha0, ha1, ha0c, ha1c, hs0, hsc⟩ := ha l hll
    obtain ⟨hpl, hA⟩ := hdat l hll ρ x hx q0 q1
    set y := img h (base l) l x
    set W := moveC (U l) (A' l)
    have hbx : ∀ ν z, (Bm y h z ∨ Bp y h ρ z) → (Bm y h (z + unit (nn l) ν) ∨ Bp y h ρ (z + unit (nn l) ν)) →
        V l ν z = W ν z := fun ν z h1 h2 => by
      obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 ⟨h1, h2⟩
      exact (hVB l hll ν x' hx' r0 r1).1
    have hf := relLog_fun_local (y := y) (μ := ρ) (h := h) hn2 hbx
    set P := restrictBoxL (N := N) y h ρ
    have hPB : ∀ B, P B = restrictF B (InBoxB y h ρ) := fun B => rfl
    have hR : DifferentiableAt ℂ (fun a => P (Bf a l)) a₀ := by
      refine differentiableAt_pi.2 fun ν => differentiableAt_pi.2 fun z => ?_
      simp only [hPB, restrictF]
      split_ifs with hb
      · obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 hb
        exact ih hll.le ν x' hx' r0 r1
      · exact differentiableAt_const _
    have hRB : ‖P (Bf a₀ l)‖ ≤ s₀ l := by
      rw [hPB]
      refine norm_restrictF_box_le hs0 fun ν z hb => ?_
      obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 hb
      exact (hVB l hll ν x' hx' r0 r1).2
    have hPP : P (P (Bf a₀ l)) = P (Bf a₀ l) := by simp only [hPB, restrictF_restrictF]
    have hd : DifferentiableAt ℂ (fun B => relLog W B y ρ h) (P (Bf a₀ l)) :=
      hdiff ρ (U l) (hU l) (hn l) y (a₀' l) (a₁' l) ha0 ha1 (ha0c.trans (hcd' ρ)) (ha1c.trans (hcd' ρ)) hpl
        (A' l) hA (P (Bf a₀ l)) (by rw [← hPB, hPP]; exact hRB.trans_lt (hsc.trans_le (hcd' ρ)))
    have hfun : (fun a => Bf a (l + 1) ρ (img h (base (l + 1)) (l + 1) x)) =
        (fun B => relLog W B y ρ h) ∘ (fun a => P (Bf a l)) := by
      funext a
      simp only [Function.comp, hrel l hll ρ x hx q0 q1 a]
      rw [congrFun hf (Bf a l), relLog_box hn2 W y ρ (Bf a l), ← hPB (Bf a l)]
    rw [hfun]
    exact hd.comp a₀ hR


open Classical in
/-- The exponents of the core's `𝐔 = e^{iaA'}U` in the axial gauge, `X(A') = (1/i) Log 𝐔^u` on the bonds of the box of
the bond and `0` elsewhere. -/
def Xax {n : ℕ} [NeZero n] (U : Config N n) (y : Site n) (h : ℕ) (μ : Fin 4) (A' : Fin 4 → Site n → Mat) :
    Fin 4 → Site n → Mat :=
  fun ρ z => if BoxBond y h μ ρ z then (1 / Complex.I) • LogM ((((moveC U A').gauge (uG U y h)) ρ z : GLN) : Mat)
    else 0

open Classical in
/-- **`prop:relative-average`(i), the holomorphy in `(A', A)` for the general `U`**: the map
`(A', B) ↦ (1/i) log 𝓜_{e^{iaA'}U}(B)(c)` is holomorphic near `(A'₀, B₀)` with `‖aA'₀‖_{∞,box}, ‖B₀‖_{∞,box} < c`, `U` a
gauge field with `|U(∂p) - id| ≤ α₀ ≤ c` on the box: in the axial gauge it is
`(1/i) log 𝓜_{𝐔_{X(A')}}(Ad_uB|_{box})(c)`, and `A' ↦ X(A') = (1/i) Log (e^{iaA'}U)^u` is holomorphic. -/
theorem relLog_core_pair_differentiableAt (h : ℕ) (μ : Fin 4) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h + 4 ≤ n → ∀ (y : Site n) (α₀ : ℝ),
        0 ≤ α₀ → α₀ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
          hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
        ∀ A'₀ B₀ : Fin 4 → Site n → Mat, ‖restrictF A'₀ (InBoxB y h μ)‖ < c →
          ‖restrictF B₀ (InBoxB y h μ)‖ < c →
          DifferentiableAt ℂ (fun p : (Fin 4 → Site n → Mat) × (Fin 4 → Site n → Mat) =>
            relLog (moveC U p.1) p.2 y μ h) (A'₀, B₀) := by
  obtain ⟨ci, hci, hpol⟩ := uniform_polydisc (N := N) h μ
  set K := redK N h
  have hK4 : 4 ≤ K := four_le_redK N h
  have hKpos : 0 < K := by linarith
  set c := min (min (ci / (2 * K)) (1 / (8 * K))) ci with hc_def
  have hc1 : c ≤ ci / (2 * K) := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ 1 / (8 * K) := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ ci := min_le_right _ _
  refine ⟨c, lt_min (lt_min (by positivity) (by positivity)) hci, ?_⟩
  intro n _ U hU hn y α₀ hα₀ hα₀c hplq A'₀ B₀ hA₀ hB₀
  have hn2 : 4 * h + 2 ≤ n := by omega
  have hKc : K * c ≤ ci / 2 := by
    calc K * c ≤ K * (ci / (2 * K)) := mul_le_mul_of_nonneg_left hc1 hKpos.le
      _ = ci / 2 := by field_simp
  have hK8 : K * c ≤ 1 / 8 := by
    calc K * c ≤ K * (1 / (8 * K)) := mul_le_mul_of_nonneg_left hc2 hKpos.le
      _ = 1 / 8 := by field_simp
  set u := uG U y h
  have hu : ∀ z, ((u z : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := fun z => hol_unitary' U hU _
  -- the reduction at every `A'` small on the box gives `X(A')`
  have hred : ∀ A' : Fin 4 → Site n → Mat, ‖restrictF A' (InBoxB y h μ)‖ < c →
      ‖Xax U y h μ A'‖ ≤ K * c ∧ ∀ ρ z, BoxBond y h μ ρ z → ((moveC U A').gauge u) ρ z = UX (Xax U y h μ A') ρ z := by
    intro A' hA'
    have hA : ∀ ρ z, BoxBond y h μ ρ z → ‖A' ρ z‖ ≤ ‖restrictF A' (InBoxB y h μ)‖ := fun ρ z hb => by
      have := (norm_le_pi_norm (restrictF A' (InBoxB y h μ) ρ) z).trans
        (norm_le_pi_norm (restrictF A' (InBoxB y h μ)) ρ)
      rwa [restrictF_box_apply _ hb] at this
    obtain ⟨X, hXc, -, hag, hl, hz⟩ := reduce_box_supp hU hn y μ hα₀ (norm_nonneg _) hα₀c hA'.le hc2 hplq A' hA
    have hX : X = Xax U y h μ A' := by
      funext ρ z
      simp only [Xax]
      split_ifs with hb
      · exact hl ρ z hb
      · exact hz ρ z hb
    subst hX
    exact ⟨hXc, hag⟩
  obtain ⟨hX0c, hag0⟩ := hred A'₀ hA₀
  -- `A' ↦ X(A')` is holomorphic at `A'₀`
  have hXd : DifferentiableAt ℂ (Xax U y h μ) A'₀ := by
    refine differentiableAt_pi.2 fun ρ => differentiableAt_pi.2 fun z => ?_
    by_cases hb : BoxBond y h μ ρ z
    · have e : (fun A' => Xax U y h μ A' ρ z) =
          fun A' => (1 / Complex.I) • LogM ((((moveC U A').gauge u) ρ z : GLN) : Mat) := by
        funext A'; simp [Xax, hb]; rfl
      rw [e]
      have hm : DifferentiableAt ℂ (fun A' : Fin 4 → Site n → Mat =>
          ((((moveC U A').gauge u) ρ z : GLN) : Mat)) A'₀ := by
        simp only [Config.gauge, Units.val_mul]
        exact ((differentiableAt_const _).mul (moveC_differentiableAt U A'₀ ρ z)).mul (differentiableAt_const _)
      have hW : ‖((((moveC U A'₀).gauge u) ρ z : GLN) : Mat) - 1‖ < 1 := by
        rw [hag0 ρ z hb]
        show ‖((expU (Complex.I • Xax U y h μ A'₀ ρ z) * oneC (N := N) ρ z : GLN) : Mat) - 1‖ < 1
        simp only [oneC, mul_one, expU_val]
        have hXz : ‖Complex.I • Xax U y h μ A'₀ ρ z‖ ≤ 1 / 8 := by
          rw [CoreLean.norm_I_smul]
          exact ((norm_le_pi_norm (Xax U y h μ A'₀ ρ) z).trans (norm_le_pi_norm _ ρ)).trans (hX0c.trans hK8)
        have h1 := (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (Complex.I • Xax U y h μ A'₀ ρ z)).trans
          (exp_sub_one_le_two_mul (norm_nonneg _) hXz (by norm_num))
        linarith
      have hcomp : DifferentiableAt ℂ ((LogM (N := N)) ∘ fun A' : Fin 4 → Site n → Mat =>
          ((((moveC U A').gauge u) ρ z : GLN) : Mat)) A'₀ :=
        DifferentiableAt.comp (g := LogM (N := N)) A'₀ (analyticOnNhd_LogM (N := N) _ hW).differentiableAt hm
      exact (differentiableAt_const (1 / Complex.I)).smul hcomp
    · have e : (fun A' => Xax U y h μ A' ρ z) = fun _ => 0 := by
        funext A'; simp [Xax, hb]
      rw [e]; exact differentiableAt_const _
  -- the composite in the axial gauge
  set P := restrictBoxL (N := N) y h μ
  have hPB : ∀ B, P B = restrictF B (InBoxB y h μ) := fun B => rfl
  have hAdF : ∀ B, AdFL u B = AdF u B := fun B => rfl
  set g : (Fin 4 → Site n → Mat) × (Fin 4 → Site n → Mat) → Mat :=
    fun p => relLog (UX (N := N) (Xax U y h μ p.1)) (AdFL u (P p.2)) y μ h with hg
  have hcond0 : Cond (N := N) y μ h (Xax U y h μ A'₀, AdFL u (P B₀)) :=
    hpol y _ _ (by linarith) (by rw [hAdF, hPB, norm_AdF_unitary hu]; linarith)
  have hgd : DifferentiableAt ℂ g (A'₀, B₀) := by
    have hd := relLog_pair_differentiableAt hcond0
    have hX1 : DifferentiableAt ℂ (fun p : (Fin 4 → Site n → Mat) × (Fin 4 → Site n → Mat) =>
        Xax U y h μ p.1) (A'₀, B₀) :=
      DifferentiableAt.comp (g := Xax U y h μ) (f := Prod.fst) (A'₀, B₀) hXd differentiableAt_fst
    have hX2 : DifferentiableAt ℂ (fun p : (Fin 4 → Site n → Mat) × (Fin 4 → Site n → Mat) =>
        AdFL u (P p.2)) (A'₀, B₀) :=
      (AdFL u).differentiableAt.comp (A'₀, B₀) (P.differentiableAt.comp (A'₀, B₀) differentiableAt_snd)
    have hlin : DifferentiableAt ℂ (fun p : (Fin 4 → Site n → Mat) × (Fin 4 → Site n → Mat) =>
        ((Xax U y h μ p.1, AdFL u (P p.2)) : PairSp N n)) (A'₀, B₀) := hX1.prodMk hX2
    exact DifferentiableAt.comp (f := fun p : (Fin 4 → Site n → Mat) × (Fin 4 → Site n → Mat) =>
      ((Xax U y h μ p.1, AdFL u (P p.2)) : PairSp N n)) (A'₀, B₀) hd hlin
  have hopen : IsOpen {p : (Fin 4 → Site n → Mat) × (Fin 4 → Site n → Mat) | ‖P p.1‖ < c ∧ ‖P p.2‖ < ci} :=
    (isOpen_lt (continuous_norm.comp (P.continuous.comp continuous_fst)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (P.continuous.comp continuous_snd)) continuous_const)
  have hev : (fun p : (Fin 4 → Site n → Mat) × (Fin 4 → Site n → Mat) => relLog (moveC U p.1) p.2 y μ h)
      =ᶠ[𝓝 (A'₀, B₀)] g := by
    filter_upwards [hopen.mem_nhds (show (A'₀, B₀) ∈ {p : (Fin 4 → Site n → Mat) × (Fin 4 → Site n → Mat) |
      ‖P p.1‖ < c ∧ ‖P p.2‖ < ci} from ⟨by rw [hPB]; exact hA₀, by rw [hPB]; linarith⟩)] with p hp
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hXc, hag⟩ := hred p.1 (by rw [← hPB]; exact hp1)
    rw [relLog_box hn2 (moveC U p.1) y μ p.2]
    have hc := hpol y (Xax U y h μ p.1) (AdF u (restrictF p.2 (InBoxB y h μ))) (by linarith)
      (by rw [norm_AdF_unitary hu, ← hPB]; exact hp2)
    rw [relLog_reduce hU hn hag _ hc]
    rfl
  exact (hev.differentiableAt_iff).2 hgd

end RelativeAverage
end CoreLean

end
