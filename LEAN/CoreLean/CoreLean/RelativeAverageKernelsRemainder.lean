/-
`lem:average-kernels` of BALABAN_CORE.tex, continued: `lem:remainder-kernel` on the levels.

Part 2 of the declarations of `RelativeAverageKernels`, which imports all parts; the parts are a linear chain in the
original order.
-/
module

public import CoreLean.RelativeAverageKernelsCount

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

/-! ### `lem:remainder-kernel` -/

open Classical in
lemma ell1_mono {h nl l : ℕ} {μ : Fin 4} {f g : (Fin 4 → ℤ) → Fin 4 → ℝ}
    (hfg : ∀ x ν, RB h nl μ l x ν → f x ν ≤ g x ν) : ell1 h nl μ l f ≤ ell1 h nl μ l g :=
  Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun ν _ => by
    split_ifs with hb
    · exact hfg x ν hb
    · exact le_rfl

open Classical in
lemma ell1_add {h nl l : ℕ} {μ : Fin 4} (f g : (Fin 4 → ℤ) → Fin 4 → ℝ) :
    ell1 h nl μ l (fun x ν => f x ν + g x ν) = ell1 h nl μ l f + ell1 h nl μ l g := by
  simp only [ell1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ν _ => ?_
  split_ifs <;> simp

open Classical in
lemma ell1_smul {h nl l : ℕ} {μ : Fin 4} (c : ℝ) (f : (Fin 4 → ℤ) → Fin 4 → ℝ) :
    ell1 h nl μ l (fun x ν => c * f x ν) = c * ell1 h nl μ l f := by
  simp only [ell1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ν _ => ?_
  split_ifs <;> simp

open Classical in
lemma ell1_nonneg {h nl l : ℕ} {μ : Fin 4} {f : (Fin 4 → ℤ) → Fin 4 → ℝ} (hf : ∀ x ν, 0 ≤ f x ν) :
    0 ≤ ell1 h nl μ l f :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun ν _ => by split_ifs; exacts [hf x ν, le_rfl]

open Classical in
/-- `Σ_{c'}‖X‖_{∞,box(c')} ≤ 8Σ_{b'}‖X(b')‖`. -/
lemma ell1_restrict_le {n : ℕ} [NeZero n] {h nl l : ℕ} (hn : 4 * h + 4 ≤ n) {μ : Fin 4} (y : Site n)
    (X : Fin 4 → Site n → Mat) :
    ell1 h nl μ (l + 1) (fun x ρ => ‖restrictF X (InBoxB (img h y l x) h ρ)‖) ≤
      8 * ell1 h nl μ l (fun x ν => ‖X ν (img h y l x)‖) := by
  refine le_trans ?_ (sum_box_le h nl l μ (f := fun x ν => ‖X ν (img h y l x)‖) fun _ _ => norm_nonneg _)
  simp only [ell1]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun ρ _ => ?_
  by_cases hb : RB h nl μ (l + 1) x ρ
  · rw [if_pos hb]
    obtain ⟨hx, q0, q1⟩ := hb
    refine (restrict_le_sum_box hn y hx q0 q1 X).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun ν _ => ?_
    simp only [show RB h nl μ (l + 1) x ρ from ⟨hx, q0, q1⟩, true_and]
  · rw [if_neg hb]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs; exacts [norm_nonneg _, le_rfl]

open Classical in
/-- **One step of the kernel bound for one form**: `Σ_{c'}‖LQ(V_l)X(c')‖ ≤ (L⁻³ + 8C(α₀⁽ˡ⁾ + α₁⁽ˡ⁾))Σ_{b'}‖X(b')‖`. -/
theorem kernel_step1 (h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U V : ∀ l, Config N (nn l))
      (A' : ∀ l, Fin 4 → Site (nn l) → Mat) (a₀ a₁ : ℕ → ℝ),
      (∀ l, U l |>.IsGaugeField) →
      (∀ l, l < nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        V l ν (img h (base l) l x) = moveC (U l) (A' l) ν (img h (base l) l x)) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        (∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
          hs (((plaq (U l) μ' ν' z : GLN) : Mat) - 1) ≤ a₀ l) ∧
        (∀ ν z, BoxBond (img h (base l) l x) h ρ ν z → ‖A' l ν z‖ ≤ a₁ l)) →
      (∀ l, l < nl → 0 ≤ a₀ l ∧ 0 ≤ a₁ l ∧ a₀ l ≤ c ∧ a₁ l ≤ c) →
      ∀ l, l < nl → ∀ X : Fin 4 → Site (nn l) → Mat,
        ell1 h nl μ (l + 1) (fun x ν => ‖((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ν h X‖) ≤
          ((((2 * h + 1 : ℕ) : ℝ) ^ 3)⁻¹ + 8 * C * (a₀ l + a₁ l)) *
            ell1 h nl μ l (fun x ν => ‖X ν (img h (base l) l x)‖) := by
  choose cp Cp hcp hCp hpert using fun ρ : Fin 4 => pert_bound (N := N) h ρ
  set c := Finset.univ.inf' Finset.univ_nonempty cp
  set C := Finset.univ.sup' Finset.univ_nonempty Cp
  have hc0 : 0 < c := (Finset.lt_inf'_iff _).2 fun ρ _ => hcp ρ
  have hcle : ∀ ρ, c ≤ cp ρ := fun ρ => Finset.inf'_le _ (Finset.mem_univ ρ)
  have hCle : ∀ ρ, Cp ρ ≤ C := fun ρ => Finset.le_sup' _ (Finset.mem_univ ρ)
  have hC0 : 0 ≤ C := (hCp 0).trans (hCle 0)
  refine ⟨c, C, hc0, hC0, ?_⟩
  intro nl μ nn _ hn base U V A' a₀ a₁ hU hVU hdat ha l hl X
  have hn2 : 4 * h + 2 ≤ nn l := by have := hn l; omega
  obtain ⟨ha0, ha1, ha0c, ha1c⟩ := ha l hl
  set f : (Fin 4 → ℤ) → Fin 4 → ℝ := fun x ν => ‖X ν (img h (base l) l x)‖ with hf
  have hf0 : ∀ x ν, 0 ≤ f x ν := fun x ν => norm_nonneg _
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLr
  have hL0 : 0 < Lr := by positivity
  set α := a₀ l + a₁ l
  -- the bound at one bond of the level `l + 1`
  have hbond : ∀ x ρ, (if RB h nl μ (l + 1) x ρ then ‖((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h X‖ else 0) ≤
      (Lr ^ 4)⁻¹ * ∑ xp : Pts h, ∑ j ∈ Finset.range (2 * h + 1),
        (if RB h nl μ (l + 1) x ρ then f (x + Lz h ^ l • (offP h xp + (j : ℤ) • Pi.single ρ 1)) ρ else 0) +
      C * α * ∑ x' ∈ boxPts h nl l, ∑ ν : Fin 4,
        (if RB h nl μ (l + 1) x ρ ∧ RB h nl μ l x' ν ∧ Pbox h l x ρ x' ν then f x' ν else 0) := by
    intro x ρ
    by_cases hb : RB h nl μ (l + 1) x ρ
    · obtain ⟨hx, q0, q1⟩ := hb
      have hb' : RB h nl μ (l + 1) x ρ := ⟨hx, q0, q1⟩
      simp only [hb', if_true, true_and]
      set y := img h (base l) l x
      have hbox : ∀ ν z, (Bm y h z ∨ Bp y h ρ z) → (Bm y h (z + unit (nn l) ν) ∨ Bp y h ρ (z + unit (nn l) ν)) →
          V l ν z = moveC (U l) (A' l) ν z := fun ν z h1 h2 => by
        obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 ⟨h1, h2⟩
        exact hVU l hl ν x' hx' r0 r1
      have hQ : Qlin (V l) y ρ h = Qlin (moveC (U l) (A' l)) y ρ h := by
        simp only [Qlin, relLog_fun_local (y := y) (μ := ρ) (h := h) hn2 hbox]
      obtain ⟨hpl, hA⟩ := hdat l hl ρ x hx q0 q1
      have hp := hpert ρ (U l) (hU l) (hn l) y (a₀ l) (a₁ l) ha0 ha1 (ha0c.trans (hcle ρ)) (ha1c.trans (hcle ρ))
        hpl (A' l) hA X
      have hq := norm_Q0L_lines (h := h) (hU l) y ρ X
      have hR := restrict_le_sum_box (nl := nl) (μ := μ) (hn l) (base l) hx q0 q1 X
      have hxl := CoreLean.AxialStraightLattice.lat_le hx
      have hlines : ∑ xp : Pts h, ∑ j ∈ Finset.range (2 * h + 1),
          ‖X ρ (ofs y (offP h xp) + j • unit (nn l) ρ)‖ =
          ∑ xp : Pts h, ∑ j ∈ Finset.range (2 * h + 1), f (x + Lz h ^ l • (offP h xp + (j : ℤ) • Pi.single ρ 1)) ρ := by
        refine Finset.sum_congr rfl fun xp _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [hf, y, line_site (base l) hxl ρ xp j]
      rw [hQ]
      have e : ((2 * h + 1 : ℕ) : ℂ) • Qlin (moveC (U l) (A' l)) y ρ h X =
          Q0L (U l) y ρ h X + (((2 * h + 1 : ℕ) : ℂ) • Qlin (moveC (U l) (A' l)) y ρ h X -
            Q0L (U l) y ρ h X) := by abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [← hlines]; exact hq
      · refine hp.trans ?_
        have hCα : Cp ρ * α ≤ C * α := mul_le_mul_of_nonneg_right (hCle ρ) (by positivity)
        calc Cp ρ * α * ‖restrictF X (InBoxB y h ρ)‖ ≤ C * α * ‖restrictF X (InBoxB y h ρ)‖ :=
              mul_le_mul_of_nonneg_right hCα (norm_nonneg _)
          _ ≤ C * α * _ := mul_le_mul_of_nonneg_left hR (by positivity)
    · rw [if_neg hb]
      have h1 : 0 ≤ (Lr ^ 4)⁻¹ * ∑ xp : Pts h, ∑ j ∈ Finset.range (2 * h + 1),
          (if RB h nl μ (l + 1) x ρ then f (x + Lz h ^ l • (offP h xp + (j : ℤ) • Pi.single ρ 1)) ρ else 0) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs <;> first | exact hf0 _ _ | exact le_rfl)
      have h2 : 0 ≤ C * α * ∑ x' ∈ boxPts h nl l, ∑ ν : Fin 4,
          (if RB h nl μ (l + 1) x ρ ∧ RB h nl μ l x' ν ∧ Pbox h l x ρ x' ν then f x' ν else 0) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
          split_ifs <;> first | exact hf0 _ _ | exact le_rfl)
      linarith
  -- sum over the bonds of the level `l + 1`
  have hlin := sum_lines_le h nl l μ hf0
  have hbx := sum_box_le h nl l μ hf0
  have hsum : ell1 h nl μ (l + 1) (fun x ν => ‖((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ν h X‖) ≤
      (Lr ^ 4)⁻¹ * ∑ x ∈ boxPts h nl (l + 1), ∑ ρ : Fin 4, ∑ xp : Pts h, ∑ j ∈ Finset.range (2 * h + 1),
        (if RB h nl μ (l + 1) x ρ then f (x + Lz h ^ l • (offP h xp + (j : ℤ) • Pi.single ρ 1)) ρ else 0) +
      C * α * ∑ x ∈ boxPts h nl (l + 1), ∑ ρ : Fin 4, ∑ x' ∈ boxPts h nl l, ∑ ν : Fin 4,
        (if RB h nl μ (l + 1) x ρ ∧ RB h nl μ l x' ν ∧ Pbox h l x ρ x' ν then f x' ν else 0) := by
    simp only [ell1, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun ρ _ => by
      simpa only [Finset.mul_sum] using hbond x ρ
  refine hsum.trans ?_
  have hCα0 : 0 ≤ C * α := by positivity
  calc (Lr ^ 4)⁻¹ * _ + C * α * _ ≤ (Lr ^ 4)⁻¹ * (Lr * ell1 h nl μ l f) + C * α * (8 * ell1 h nl μ l f) :=
        add_le_add (mul_le_mul_of_nonneg_left hlin (by positivity)) (mul_le_mul_of_nonneg_left hbx hCα0)
    _ = ((Lr ^ 3)⁻¹ + 8 * C * α) * ell1 h nl μ l f := by
        field_simp


open Classical in
/-- **`lem:remainder-kernel`**: under the per-level hypotheses with data at most `eL^{-(n-l)}`, the forms
`B_{l+1} = (1/i) log 𝓜_{V_l}(B_l)` with `‖B_0‖ ≤ tL^{-n}`, the derivatives `δ_{l+1} = LQ(V_l)δ_l + C'(V_l; B_l)δ_l` of the
forms in the direction `δ_0 = A₁` (the core's `δ^{(l+1)} = Q^{(l)}δ^{(l)} + Y_l`), and the linear parts
`D_{l+1} = LQ(V_l)D_l`, `D_0 = A₁`, satisfy `Σ_{c'}‖δ_n(c') - D_n(c')‖ ≤ 32L³C₃tL^{-3n}Σ_{b'}‖A₁(b')‖`. For `A₁` supported
on one bond `b` this is `‖(𝖢'_n(A)A₁)(c)‖ ≤ 32C₃L³a_j(a_i/a_j)⁴‖A₁(b)‖‖A‖_∞` (`eq:remainder-kernel`). -/
theorem remainder_kernel (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C C₃ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 ≤ C₃ ∧ ∀ (nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U V : ∀ l, Config N (nn l))
      (A' B δ D : ∀ l, Fin 4 → Site (nn l) → Mat) (a₀ a₁ : ℕ → ℝ) (t e : ℝ),
      (∀ l, U l |>.IsGaugeField) →
      (∀ l, l < nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        V l ν (img h (base l) l x) = moveC (U l) (A' l) ν (img h (base l) l x)) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        (∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
          hs (((plaq (U l) μ' ν' z : GLN) : Mat) - 1) ≤ a₀ l) ∧
        (∀ ν z, BoxBond (img h (base l) l x) h ρ ν z → ‖A' l ν z‖ ≤ a₁ l)) →
      (∀ l, l < nl → 0 ≤ a₀ l ∧ 0 ≤ a₁ l ∧ a₀ l + a₁ l ≤ e * ((((2 * h + 1 : ℕ) : ℝ)) ^ (nl - l))⁻¹) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        B (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = relLog (V l) (B l) (img h (base l) l x) ρ h ∧
        δ (l + 1) ρ (img h (base (l + 1)) (l + 1) x) =
          ((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (δ l) +
            fderiv ℂ (fun B' => Crem (V l) B' (img h (base l) l x) ρ h) (B l) (δ l) ∧
        D (l + 1) ρ (img h (base (l + 1)) (l + 1) x) =
          ((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (D l)) →
      0 ≤ t → 0 ≤ e → e ≤ c → 2 * t < c → C * (e + 2 * t) ≤ 1 →
      (((2 * h + 1 : ℕ) : ℝ)) ^ 3 * (8 * C * e + 16 * C₃ * t) ≤ 1 →
      (∀ ν x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Lz h ^ 0 • Pi.single ν 1) →
        ‖B 0 ν (img h (base 0) 0 x)‖ ≤ t * ((((2 * h + 1 : ℕ) : ℝ)) ^ nl)⁻¹ ∧
        δ 0 ν (img h (base 0) 0 x) = D 0 ν (img h (base 0) 0 x)) →
      ell1 h nl μ nl (fun x ν => ‖δ nl ν (img h (base nl) nl x) - D nl ν (img h (base nl) nl x)‖) ≤
        32 * (((2 * h + 1 : ℕ) : ℝ)) ^ 3 * C₃ * t * ((((2 * h + 1 : ℕ) : ℝ) ^ 3)⁻¹) ^ nl *
          ell1 h nl μ 0 (fun x ν => ‖D 0 ν (img h (base 0) 0 x)‖) := by
  obtain ⟨cf, Cf, hcf, hCf, hof⟩ := order_forms (N := N) h hh
  obtain ⟨ck, Ck, hck, hCk, hks⟩ := kernel_step1 (N := N) h
  choose cb C0 C1 C2 C3 hcb hC0 hC1 hC2 hC3 hbox using fun ρ : Fin 4 => relative_average_box (N := N) h ρ
  set cbm := Finset.univ.inf' Finset.univ_nonempty cb
  set C3m := Finset.univ.sup' Finset.univ_nonempty C3
  have hcbm : ∀ ρ, cbm ≤ cb ρ := fun ρ => Finset.inf'_le _ (Finset.mem_univ ρ)
  have hC3m : ∀ ρ, C3 ρ ≤ C3m := fun ρ => Finset.le_sup' _ (Finset.mem_univ ρ)
  have hcbm0 : 0 < cbm := (Finset.lt_inf'_iff _).2 fun ρ _ => hcb ρ
  have hC3m0 : 0 ≤ C3m := (hC3 0).trans (hC3m 0)
  refine ⟨min cf (min ck cbm), max Cf Ck, C3m, lt_min hcf (lt_min hck hcbm0), hCf.trans (le_max_left _ _),
    hC3m0, ?_⟩
  intro nl μ nn _ hn base U V A' B δ D a₀ a₁ t e hU hVU hdat ha hrel ht he hec htc hCE hsm h0
  have hcf' : min cf (min ck cbm) ≤ cf := min_le_left _ _
  have hck' : min cf (min ck cbm) ≤ ck := (min_le_right _ _).trans (min_le_left _ _)
  have hcb' : min cf (min ck cbm) ≤ cbm := (min_le_right _ _).trans (min_le_right _ _)
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLr
  have hL3 : 3 ≤ Lr := by rw [hLr]; push_cast; have : (1 : ℝ) ≤ h := by exact_mod_cast hh
                          linarith
  have hL0 : 0 < Lr := by linarith
  set q : ℝ := (Lr ^ 3)⁻¹ with hq
  have hq0 : 0 < q := by positivity
  have hp1 : ∀ m, (Lr ^ m)⁻¹ ≤ 1 := fun m => inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hCEf : Cf * (e + 2 * t) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hCE
  -- the forms
  have hforms := hof nl μ nn hn base U V A' B a₀ a₁ t e hU hVU hdat (fun l hl ρ x hx q0 q1 =>
    (hrel l hl ρ x hx q0 q1).1) ha ht he (hec.trans hcf') (htc.trans_le hcf') hCEf (fun ν x hx q0 q1 =>
    (h0 ν x hx q0 q1).1)
  have hdat' : ∀ l, l < nl → 0 ≤ a₀ l ∧ 0 ≤ a₁ l ∧ a₀ l ≤ ck ∧ a₁ l ≤ ck := fun l hl => by
    obtain ⟨h1, h2, h3⟩ := ha l hl
    have : e * (Lr ^ (nl - l))⁻¹ ≤ e := mul_le_of_le_one_right he (hp1 (nl - l))
    exact ⟨h1, h2, by linarith only [h2, h3, this, hec.trans hck'], by linarith only [h1, h3, this, hec.trans hck']⟩
  have hks' := hks nl μ nn hn base U V A' a₀ a₁ hU hVU hdat hdat'
  set Eδ : ℕ → ℝ := fun l => ell1 h nl μ l (fun x ν => ‖δ l ν (img h (base l) l x)‖) with hEδ
  set ER : ℕ → ℝ := fun l => ell1 h nl μ l (fun x ν => ‖δ l ν (img h (base l) l x) - D l ν (img h (base l) l x)‖)
    with hER
  have hEδ0 : ∀ l, 0 ≤ Eδ l := fun l => ell1_nonneg fun _ _ => norm_nonneg _
  have hER0 : ∀ l, 0 ≤ ER l := fun l => ell1_nonneg fun _ _ => norm_nonneg _
  set α : ℕ → ℝ := fun l => if l < nl then a₀ l + a₁ l else 0 with hα
  have hα0 : ∀ l, 0 ≤ α l := fun l => by
    simp only [hα]; split_ifs with hl
    · obtain ⟨h1, h2, -⟩ := ha l hl; exact add_nonneg h1 h2
    · exact le_rfl
  -- the bound of one step, for `δ` and for `δ - D`
  have hstep : ∀ l, l < nl →
      Eδ (l + 1) ≤ (q + (8 * Max.max Cf Ck * α l + 16 * C3m * t * (Lr ^ (nl - l))⁻¹)) * Eδ l ∧
      ER (l + 1) ≤ (q + 8 * Max.max Cf Ck * α l) * ER l + 16 * C3m * t * (Lr ^ (nl - l))⁻¹ * Eδ l := by
    intro l hl
    have hn2 : 4 * h + 2 ≤ nn l := by have := hn l; omega
    have hαl : α l = a₀ l + a₁ l := by simp only [hα, if_pos hl]
    obtain ⟨ha0, ha1, -⟩ := ha l hl
    set ql := (Lr ^ (nl - l))⁻¹
    have hql : ql ≤ 1 := hp1 _
    -- the derivative of the remainder at one bond
    have hY : ∀ x ρ, RB h nl μ (l + 1) x ρ →
        ‖fderiv ℂ (fun B' => Crem (V l) B' (img h (base l) l x) ρ h) (B l) (δ l)‖ ≤
          2 * C3m * t * ql * ‖restrictF (δ l) (InBoxB (img h (base l) l x) h ρ)‖ := by
      intro x ρ ⟨hx, q0, q1⟩
      set y := img h (base l) l x
      have hbx : ∀ ν z, (Bm y h z ∨ Bp y h ρ z) → (Bm y h (z + unit (nn l) ν) ∨ Bp y h ρ (z + unit (nn l) ν)) →
          V l ν z = moveC (U l) (A' l) ν z := fun ν z h1 h2 => by
        obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 ⟨h1, h2⟩
        exact hVU l hl ν x' hx' r0 r1
      have hf := relLog_fun_local (y := y) (μ := ρ) (h := h) hn2 hbx
      have hQ : Qlin (V l) y ρ h = Qlin (moveC (U l) (A' l)) y ρ h := by simp only [Qlin, hf]
      have hCf : (fun B' => Crem (V l) B' y ρ h) = (fun B' => Crem (moveC (U l) (A' l)) B' y ρ h) := by
        funext B'
        simp only [Crem, hQ]
        rw [congrFun hf B']
      obtain ⟨hpl, hA⟩ := hdat l hl ρ x hx q0 q1
      have hRB : ‖restrictF (B l) (InBoxB y h ρ)‖ ≤ 2 * t * ql := by
        refine norm_restrictF_box_le (by positivity) fun ν z hb => ?_
        obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 hb
        exact hforms l hl.le ν x' hx' r0 r1
      have hae : a₀ l + a₁ l ≤ e := (ha l hl).2.2.trans (mul_le_of_le_one_right he hql)
      obtain ⟨-, -, hrem⟩ := hbox ρ (U l) (hU l) (hn l) y (a₀ l) (a₁ l) ha0 ha1
        ((by linarith : a₀ l ≤ e).trans ((hec.trans hcb').trans (hcbm ρ)))
        ((by linarith : a₁ l ≤ e).trans ((hec.trans hcb').trans (hcbm ρ))) hpl (A' l) hA (B l)
      have hlt : ‖restrictF (B l) (InBoxB y h ρ)‖ < cb ρ := by
        have : 2 * t * ql ≤ 2 * t := mul_le_of_le_one_right (mul_nonneg zero_le_two ht) hql
        linarith only [hRB, this, htc.trans_le (hcb'.trans (hcbm ρ))]
      rw [hCf]
      refine ((hrem hlt).2 (δ l)).trans ?_
      have h1 : C3 ρ * ‖restrictF (B l) (InBoxB y h ρ)‖ ≤ C3m * (2 * t * ql) :=
        mul_le_mul (hC3m ρ) hRB (norm_nonneg _) hC3m0
      calc C3 ρ * ‖restrictF (B l) (InBoxB y h ρ)‖ * ‖restrictF (δ l) (InBoxB y h ρ)‖
          ≤ C3m * (2 * t * ql) * ‖restrictF (δ l) (InBoxB y h ρ)‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = 2 * C3m * t * ql * ‖restrictF (δ l) (InBoxB y h ρ)‖ := by ring
    have hrestr := ell1_restrict_le (nl := nl) (μ := μ) (l := l) (hn l) (base l) (δ l)
    have hk1 := hks' l hl (δ l)
    have hk2 := hks' l hl (δ l - D l)
    have hc0 : 0 ≤ 2 * C3m * t * ql := by positivity
    rw [← hαl] at hk1 hk2
    constructor
    · -- `δ`
      have hpt : ∀ x ρ, RB h nl μ (l + 1) x ρ → ‖δ (l + 1) ρ (img h (base (l + 1)) (l + 1) x)‖ ≤
          ‖((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (δ l)‖ +
            2 * C3m * t * ql * ‖restrictF (δ l) (InBoxB (img h (base l) l x) h ρ)‖ := fun x ρ hb => by
        obtain ⟨hx, q0, q1⟩ := hb
        rw [(hrel l hl ρ x hx q0 q1).2.1]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (hY x ρ ⟨hx, q0, q1⟩))
      calc Eδ (l + 1) ≤ ell1 h nl μ (l + 1) (fun x ρ =>
              ‖((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (δ l)‖ +
                2 * C3m * t * ql * ‖restrictF (δ l) (InBoxB (img h (base l) l x) h ρ)‖) := ell1_mono hpt
        _ = _ + 2 * C3m * t * ql * _ := by rw [ell1_add, ell1_smul]
        _ ≤ (q + 8 * Ck * α l) * Eδ l + 2 * C3m * t * ql * (8 * Eδ l) :=
            add_le_add hk1 (mul_le_mul_of_nonneg_left hrestr hc0)
        _ ≤ (q + (8 * Max.max Cf Ck * α l + 16 * C3m * t * ql)) * Eδ l := by
            have : 8 * Ck * α l ≤ 8 * Max.max Cf Ck * α l :=
              mul_le_mul_of_nonneg_right (by linarith [le_max_right Cf Ck]) (hα0 l)
            have k := mul_le_mul_of_nonneg_right this (hEδ0 l)
            linarith only [k]
    · -- `δ - D`
      have hpt : ∀ x ρ, RB h nl μ (l + 1) x ρ →
          ‖δ (l + 1) ρ (img h (base (l + 1)) (l + 1) x) - D (l + 1) ρ (img h (base (l + 1)) (l + 1) x)‖ ≤
          ‖((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (δ l - D l)‖ +
            2 * C3m * t * ql * ‖restrictF (δ l) (InBoxB (img h (base l) l x) h ρ)‖ := fun x ρ hb => by
        obtain ⟨hx, q0, q1⟩ := hb
        rw [(hrel l hl ρ x hx q0 q1).2.1, (hrel l hl ρ x hx q0 q1).2.2, map_sub, smul_sub]
        have e : ((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (δ l) +
            fderiv ℂ (fun B' => Crem (V l) B' (img h (base l) l x) ρ h) (B l) (δ l) -
            ((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (D l) =
            (((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (δ l) -
              ((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (D l)) +
            fderiv ℂ (fun B' => Crem (V l) B' (img h (base l) l x) ρ h) (B l) (δ l) := by abel
        rw [e]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (hY x ρ ⟨hx, q0, q1⟩))
      have hRl : ell1 h nl μ l (fun x ν => ‖(δ l - D l) ν (img h (base l) l x)‖) = ER l := rfl
      calc ER (l + 1) ≤ ell1 h nl μ (l + 1) (fun x ρ =>
              ‖((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (δ l - D l)‖ +
                2 * C3m * t * ql * ‖restrictF (δ l) (InBoxB (img h (base l) l x) h ρ)‖) := ell1_mono hpt
        _ = _ + 2 * C3m * t * ql * _ := by rw [ell1_add, ell1_smul]
        _ ≤ (q + 8 * Ck * α l) * ER l + 2 * C3m * t * ql * (8 * Eδ l) :=
            add_le_add (hRl ▸ hk2) (mul_le_mul_of_nonneg_left hrestr hc0)
        _ ≤ (q + 8 * Max.max Cf Ck * α l) * ER l + 16 * C3m * t * ql * Eδ l := by
            have : 8 * Ck * α l ≤ 8 * Max.max Cf Ck * α l :=
              mul_le_mul_of_nonneg_right (by linarith [le_max_right Cf Ck]) (hα0 l)
            have k := mul_le_mul_of_nonneg_right this (hER0 l)
            linarith only [k]
  -- the growth of `δ`: `Eδ(l) ≤ 2qˡEδ(0)`
  set Cm := Max.max Cf Ck
  set x : ℕ → ℝ := fun l => 8 * Cm * α l + 16 * C3m * t * (if l < nl then (Lr ^ (nl - l))⁻¹ else 0) with hx
  have hx0 : ∀ l, 0 ≤ x l := fun l => by
    have := hα0 l
    have : 0 ≤ (if l < nl then (Lr ^ (nl - l))⁻¹ else 0) := by split_ifs <;> positivity
    have hCm : 0 ≤ Cm := hCf.trans (le_max_left _ _)
    simp only [hx]; positivity
  have hxsum : ∑ l ∈ Finset.range nl, x l ≤ (8 * Cm * e + 16 * C3m * t) / 2 := by
    have hg := geom_partial hL3 nl nl le_rfl
    simp only [Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at hg
    have hCm : 0 ≤ Cm := hCf.trans (le_max_left _ _)
    calc ∑ l ∈ Finset.range nl, x l ≤ ∑ l ∈ Finset.range nl, (8 * Cm * e + 16 * C3m * t) * (Lr ^ (nl - l))⁻¹ :=
          Finset.sum_le_sum fun l hl => by
            have hl' := Finset.mem_range.1 hl
            simp only [hx, hα, if_pos hl']
            have := (ha l hl').2.2
            linarith only [mul_le_mul_of_nonneg_left this (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hCm)]
      _ = (8 * Cm * e + 16 * C3m * t) * ∑ l ∈ Finset.range nl, (Lr ^ (nl - l))⁻¹ := by rw [Finset.mul_sum]
      _ ≤ (8 * Cm * e + 16 * C3m * t) * (1 / 2) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by ring
  have hexp : ∀ l, l ≤ nl → Real.exp ((∑ m ∈ Finset.range l, x m) / q) ≤ 2 := fun l hl => by
    have hs : ∑ m ∈ Finset.range l, x m ≤ ∑ m ∈ Finset.range nl, x m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl) fun m _ _ => hx0 m
    have hy0 : 0 ≤ (∑ m ∈ Finset.range l, x m) / q := div_nonneg (Finset.sum_nonneg fun m _ => hx0 m) hq0.le
    have hy1 : (∑ m ∈ Finset.range l, x m) / q ≤ 1 / 2 := by
      rw [hq, div_inv_eq_mul]
      have hL3' : 0 ≤ Lr ^ 3 := by positivity
      calc (∑ m ∈ Finset.range l, x m) * Lr ^ 3 ≤ (8 * Cm * e + 16 * C3m * t) / 2 * Lr ^ 3 :=
            mul_le_mul_of_nonneg_right (hs.trans hxsum) hL3'
        _ = Lr ^ 3 * (8 * Cm * e + 16 * C3m * t) / 2 := by ring
        _ ≤ 1 / 2 := by linarith only [hsm]
    have := GroupMean.exp_small_le hy0 (hy1.trans (by norm_num))
    linarith only [this, hy1]
  have hδit : ∀ l, l ≤ nl → Eδ l ≤ (∏ m ∈ Finset.range l, (q + 1 * x m)) * Eδ 0 := by
    intro l
    induction l with
    | zero => intro _; simp
    | succ l ih =>
      intro hl
      have hll : l < nl := by omega
      rw [Finset.prod_range_succ]
      have hxl : x l = 8 * Cm * α l + 16 * C3m * t * (Lr ^ (nl - l))⁻¹ := by simp only [hx, if_pos hll]
      calc Eδ (l + 1) ≤ (q + (8 * Cm * α l + 16 * C3m * t * (Lr ^ (nl - l))⁻¹)) * Eδ l := (hstep l hll).1
        _ ≤ (q + 1 * x l) * ((∏ m ∈ Finset.range l, (q + 1 * x m)) * Eδ 0) := by
            rw [one_mul, hxl]
            exact mul_le_mul_of_nonneg_left (ih hll.le) (by have := hx0 l; rw [hxl] at this; positivity)
        _ = _ := by ring
  have hδ2 : ∀ l, l ≤ nl → Eδ l ≤ 2 * q ^ l * Eδ 0 := fun l hl => by
    have hprod := prod_le_exp hq0 zero_le_one x hx0 l
    simp only [one_mul] at hprod
    calc Eδ l ≤ (∏ m ∈ Finset.range l, (q + 1 * x m)) * Eδ 0 := hδit l hl
      _ ≤ (q ^ l * 2) * Eδ 0 := by
          simp only [one_mul]
          exact mul_le_mul_of_nonneg_right (hprod.trans (mul_le_mul_of_nonneg_left (hexp l hl) (by positivity)))
            (hEδ0 0)
      _ = 2 * q ^ l * Eδ 0 := by ring
  -- the remainder: `ER(l) ≤ 64L³C₃tqˡσ_lEδ(0)`
  have hER0' : ER 0 = 0 := by
    refine le_antisymm ?_ (hER0 0)
    calc ER 0 ≤ ell1 h nl μ 0 (fun _ _ => (0 : ℝ)) := ell1_mono fun x ν hb => by
          obtain ⟨hx, q0, q1⟩ := hb
          rw [(h0 ν x hx q0 q1).2, sub_self, norm_zero]
      _ = 0 := by simp [ell1]
  set M := 64 * Lr ^ 3 * C3m * t with hM
  have hMq : M * q = 64 * C3m * t := by rw [hM, hq]; field_simp
  have hRit : ∀ l, l ≤ nl → ER l ≤ M * q ^ l * (∑ m ∈ Finset.range l, (Lr ^ (nl - m))⁻¹) * Eδ 0 := by
    intro l
    induction l with
    | zero => intro _; simp [hER0']
    | succ l ih =>
      intro hl
      have hll : l < nl := by omega
      have hαl : α l = a₀ l + a₁ l := by simp only [hα, if_pos hll]
      set ql := (Lr ^ (nl - l))⁻¹
      set σ := ∑ m ∈ Finset.range l, (Lr ^ (nl - m))⁻¹
      have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun m _ => by positivity
      have hσ12 : σ ≤ 1 / 2 := (geom_partial hL3 nl l hll.le).trans (by have := hp1 (nl - l); linarith only [this])
      have hql0 : 0 ≤ ql := by positivity
      have hαe : α l ≤ e * ql := by rw [hαl]; exact (ha l hll).2.2
      have hCm : 0 ≤ Cm := hCf.trans (le_max_left _ _)
      have hM0 : 0 ≤ M := by positivity
      have hEq : 0 ≤ Eδ 0 := hEδ0 0
      rw [Finset.sum_range_succ, pow_succ]
      have h1 := (hstep l hll).2
      have h2 := hδ2 l hll.le
      have h3 := ih hll.le
      -- `(q + 8Cα)Mqˡσ + 16C₃tq_l·2qˡ ≤ Mq^{l+1}(σ + q_l)`
      have hkey : 8 * Cm * α l * (M * σ) ≤ 32 * C3m * t * ql := by
        have hCe' : 8 * Lr ^ 3 * Cm * e ≤ 1 := by
          have : 0 ≤ Lr ^ 3 * (16 * C3m * t) := by positivity
          linarith only [hsm, this]
        calc 8 * Cm * α l * (M * σ) ≤ 8 * Cm * (e * ql) * (M * (1 / 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hαe (by positivity)) (mul_le_mul_of_nonneg_left hσ12 hM0)
                (mul_nonneg hM0 hσ0) (by positivity)
          _ = (8 * Lr ^ 3 * Cm * e) * (32 * C3m * t * ql) := by rw [hM]; ring
          _ ≤ 1 * (32 * C3m * t * ql) := by
              exact mul_le_mul_of_nonneg_right hCe' (by positivity)
          _ = 32 * C3m * t * ql := one_mul _
      have hqpow : 0 ≤ q ^ l := by positivity
      calc ER (l + 1) ≤ (q + 8 * Cm * α l) * ER l + 16 * C3m * t * ql * Eδ l := h1
        _ ≤ (q + 8 * Cm * α l) * (M * q ^ l * σ * Eδ 0) + 16 * C3m * t * ql * (2 * q ^ l * Eδ 0) := by
            have hq8 : 0 ≤ q + 8 * Cm * α l := by have := hα0 l; positivity
            exact add_le_add (mul_le_mul_of_nonneg_left h3 hq8) (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = q ^ l * Eδ 0 * (M * q * σ + 8 * Cm * α l * (M * σ) + 32 * C3m * t * ql) := by ring
        _ ≤ q ^ l * Eδ 0 * (M * q * σ + 64 * C3m * t * ql) := by
            have : 0 ≤ q ^ l * Eδ 0 := by positivity
            exact mul_le_mul_of_nonneg_left (by linarith only [hkey]) this
        _ = M * (q ^ l * q) * (σ + ql) * Eδ 0 := by rw [← hMq]; ring
  have hfin := hRit nl le_rfl
  have hg := geom_partial hL3 nl nl le_rfl
  simp only [Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at hg
  have hEδD : Eδ 0 = ell1 h nl μ 0 (fun x ν => ‖D 0 ν (img h (base 0) 0 x)‖) := by
    refine le_antisymm (ell1_mono fun x ν hb => ?_) (ell1_mono fun x ν hb => ?_)
    · obtain ⟨hx, q0, q1⟩ := hb; rw [(h0 ν x hx q0 q1).2]
    · obtain ⟨hx, q0, q1⟩ := hb; rw [(h0 ν x hx q0 q1).2]
  have hM0 : 0 ≤ M := by positivity
  calc ER nl ≤ M * q ^ nl * (∑ m ∈ Finset.range nl, (Lr ^ (nl - m))⁻¹) * Eδ 0 := hfin
    _ ≤ M * q ^ nl * (1 / 2) * Eδ 0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity)) (hEδ0 0)
    _ = 32 * Lr ^ 3 * C3m * t * q ^ nl * ell1 h nl μ 0 (fun x ν => ‖D 0 ν (img h (base 0) 0 x)‖) := by
        rw [hM, hEδD]; ring


/-- **`eq:remainder-kernel` at a single bond**: with the hypotheses of `remainder_kernel` and `A₁ = D_0` vanishing on the
bonds of the region other than `b = (x₀, ν₀)`, `‖δ_n(c) - D_n(c)‖ ≤ 32L³C₃tL^{-3n}‖A₁(b)‖` at every bond `c` of the
last level: `‖(𝖢'_n(A)A₁)(c)‖ ≤ 32C₃L³a_j(a_i/a_j)⁴‖A₁(b)‖‖A‖_∞`. -/
theorem remainder_kernel_single {h : ℕ} {nl : ℕ} {μ : Fin 4} {nn : ℕ → ℕ} [∀ l, NeZero (nn l)]
    {base : ∀ l, Site (nn l)} {δ D : ∀ l, Fin 4 → Site (nn l) → Mat} {x₀ : Fin 4 → ℤ} {ν₀ : Fin 4} {K : ℝ}
    (hK : ell1 h nl μ nl (fun x ν => ‖δ nl ν (img h (base nl) nl x) - D nl ν (img h (base nl) nl x)‖) ≤
      K * ell1 h nl μ 0 (fun x ν => ‖D 0 ν (img h (base 0) 0 x)‖))
    (hb0 : RB h nl μ 0 x₀ ν₀) (hsupp : ∀ x ν, RB h nl μ 0 x ν → (x, ν) ≠ (x₀, ν₀) → D 0 ν (img h (base 0) 0 x) = 0)
    {x : Fin 4 → ℤ} {ρ : Fin 4} (hb : RB h nl μ nl x ρ) :
    ‖δ nl ρ (img h (base nl) nl x) - D nl ρ (img h (base nl) nl x)‖ ≤ K * ‖D 0 ν₀ (img h (base 0) 0 x₀)‖ := by
  have he1 : ell1 h nl μ 0 (fun x ν => ‖D 0 ν (img h (base 0) 0 x)‖) = ‖D 0 ν₀ (img h (base 0) 0 x₀)‖ :=
    ell1_single (f := fun x ν => ‖D 0 ν (img h (base 0) 0 x)‖) hb0 fun x ν hb hne => by
      show ‖D 0 ν (img h (base 0) 0 x)‖ = 0
      rw [hsupp x ν hb hne, norm_zero]
  have hle : ‖δ nl ρ (img h (base nl) nl x) - D nl ρ (img h (base nl) nl x)‖ ≤
      ell1 h nl μ nl (fun x ν => ‖δ nl ν (img h (base nl) nl x) - D nl ν (img h (base nl) nl x)‖) :=
    le_ell1 (f := fun x ν => ‖δ nl ν (img h (base nl) nl x) - D nl ν (img h (base nl) nl x)‖)
      (fun x ν => norm_nonneg _) hb
  rw [he1] at hK
  exact hle.trans hK


/-- **`prop:relative-average-order`(iii), the derivative of the remainder**: under the hypotheses of `order_forms`, the
derivatives `δ_{l+1} = LQ(V_l)δ_l + C'(V_l; B_l)δ_l` of the forms in a direction `δ_0` with `‖δ_0‖ ≤ s₀`, and the linear
parts `D_{l+1} = LQ(V_l)D_l`, `D_0 = δ_0`, satisfy `‖δ_n - D_n‖ ≤ 4C₃tL^{n-1}s₀` at the last level: the derivative of
`C_n(𝐔; a_jA)` in the direction `δA` is at most `(4C₃/L)‖a_jA‖_∞‖a_j δA‖_∞`. -/
theorem order_iii_deriv (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C C₃ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 ≤ C₃ ∧ ∀ (nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U V : ∀ l, Config N (nn l))
      (A' B δ D : ∀ l, Fin 4 → Site (nn l) → Mat) (a₀ a₁ : ℕ → ℝ) (t e s₀ : ℝ),
      (∀ l, U l |>.IsGaugeField) →
      (∀ l, l < nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        V l ν (img h (base l) l x) = moveC (U l) (A' l) ν (img h (base l) l x)) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        (∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
          hs (((plaq (U l) μ' ν' z : GLN) : Mat) - 1) ≤ a₀ l) ∧
        (∀ ν z, BoxBond (img h (base l) l x) h ρ ν z → ‖A' l ν z‖ ≤ a₁ l)) →
      (∀ l, l < nl → 0 ≤ a₀ l ∧ 0 ≤ a₁ l ∧ a₀ l + a₁ l ≤ e * ((((2 * h + 1 : ℕ) : ℝ)) ^ (nl - l))⁻¹) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        B (l + 1) ρ (img h (base (l + 1)) (l + 1) x) = relLog (V l) (B l) (img h (base l) l x) ρ h ∧
        δ (l + 1) ρ (img h (base (l + 1)) (l + 1) x) =
          ((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (δ l) +
            fderiv ℂ (fun B' => Crem (V l) B' (img h (base l) l x) ρ h) (B l) (δ l) ∧
        D (l + 1) ρ (img h (base (l + 1)) (l + 1) x) =
          ((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (D l)) →
      0 ≤ t → 0 ≤ e → 0 ≤ s₀ → e ≤ c → 2 * t < c → C * (e + 2 * t) ≤ 1 → C * e + 2 * C₃ * t ≤ 1 →
      (∀ ν x, Lat (Lz h) 0 x → Rg h nl μ 0 x → Rg h nl μ 0 (x + Lz h ^ 0 • Pi.single ν 1) →
        ‖B 0 ν (img h (base 0) 0 x)‖ ≤ t * ((((2 * h + 1 : ℕ) : ℝ)) ^ nl)⁻¹ ∧
        δ 0 ν (img h (base 0) 0 x) = D 0 ν (img h (base 0) 0 x) ∧ ‖δ 0 ν (img h (base 0) 0 x)‖ ≤ s₀) →
      ∀ ν x, Lat (Lz h) nl x → Rg h nl μ nl x → Rg h nl μ nl (x + Lz h ^ nl • Pi.single ν 1) →
        ‖δ nl ν (img h (base nl) nl x) - D nl ν (img h (base nl) nl x)‖ ≤
          4 * C₃ * t * ((((2 * h + 1 : ℕ) : ℝ)) ^ nl / ((2 * h + 1 : ℕ) : ℝ)) * s₀ := by
  classical
  obtain ⟨cf, Cf, hcf, hCf, hof⟩ := order_forms (N := N) h hh
  choose cl Cl hcl hCl hlin using fun ρ : Fin 4 => linear_bound (N := N) h ρ
  choose cb C0 C1 C2 C3 hcb hC0 hC1 hC2 hC3 hbox using fun ρ : Fin 4 => relative_average_box (N := N) h ρ
  set clm := Finset.univ.inf' Finset.univ_nonempty cl
  set cbm := Finset.univ.inf' Finset.univ_nonempty cb
  set Clm := Finset.univ.sup' Finset.univ_nonempty Cl
  set C3m := Finset.univ.sup' Finset.univ_nonempty C3
  have hclm : ∀ ρ, clm ≤ cl ρ := fun ρ => Finset.inf'_le _ (Finset.mem_univ ρ)
  have hcbm : ∀ ρ, cbm ≤ cb ρ := fun ρ => Finset.inf'_le _ (Finset.mem_univ ρ)
  have hClm : ∀ ρ, Cl ρ ≤ Clm := fun ρ => Finset.le_sup' _ (Finset.mem_univ ρ)
  have hC3m : ∀ ρ, C3 ρ ≤ C3m := fun ρ => Finset.le_sup' _ (Finset.mem_univ ρ)
  have hclm0 : 0 < clm := (Finset.lt_inf'_iff _).2 fun ρ _ => hcl ρ
  have hcbm0 : 0 < cbm := (Finset.lt_inf'_iff _).2 fun ρ _ => hcb ρ
  have hClm0 : 0 ≤ Clm := (hCl 0).trans (hClm 0)
  have hC3m0 : 0 ≤ C3m := (hC3 0).trans (hC3m 0)
  refine ⟨min cf (min clm cbm), max Cf Clm, C3m, lt_min hcf (lt_min hclm0 hcbm0), hCf.trans (le_max_left _ _),
    hC3m0, ?_⟩
  intro nl μ nn _ hn base U V A' B δ D a₀ a₁ t e s₀ hU hVU hdat ha hrel ht he hs₀ hec htc hCE hCE2 h0
  have hcf' : min cf (min clm cbm) ≤ cf := min_le_left _ _
  have hcl' : min cf (min clm cbm) ≤ clm := (min_le_right _ _).trans (min_le_left _ _)
  have hcb' : min cf (min clm cbm) ≤ cbm := (min_le_right _ _).trans (min_le_right _ _)
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLr
  have hL3 : 3 ≤ Lr := by rw [hLr]; push_cast; have : (1 : ℝ) ≤ h := by exact_mod_cast hh
                          linarith
  have hL0 : 0 < Lr := by linarith
  have hp1 : ∀ m, (Lr ^ m)⁻¹ ≤ 1 := fun m => inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  set Cm := max Cf Clm
  have hCm0 : 0 ≤ Cm := hCf.trans (le_max_left _ _)
  have hCEf : Cf * (e + 2 * t) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hCE
  have hforms := hof nl μ nn hn base U V A' B a₀ a₁ t e hU hVU hdat (fun l hl ρ x hx q0 q1 =>
    (hrel l hl ρ x hx q0 q1).1) ha ht he (hec.trans hcf') (htc.trans_le hcf') hCEf (fun ν x hx q0 q1 =>
    (h0 ν x hx q0 q1).1)
  -- the bounds of one step at a bond of the level `l + 1`, in the box norms
  have hone : ∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
      Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) → ∀ X : Fin 4 → Site (nn l) → Mat,
      ‖((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h X‖ ≤
        (Lr + Cm * (a₀ l + a₁ l)) * ‖restrictF X (InBoxB (img h (base l) l x) h ρ)‖ ∧
      ‖fderiv ℂ (fun B' => Crem (V l) B' (img h (base l) l x) ρ h) (B l) X‖ ≤
        2 * C3m * t * (Lr ^ (nl - l))⁻¹ * ‖restrictF X (InBoxB (img h (base l) l x) h ρ)‖ := by
    intro l hl ρ x hx q0 q1 X
    have hn2 : 4 * h + 2 ≤ nn l := by have := hn l; omega
    obtain ⟨ha0, ha1, ha2⟩ := ha l hl
    have hae : a₀ l + a₁ l ≤ e := ha2.trans (mul_le_of_le_one_right he (hp1 (nl - l)))
    set y := img h (base l) l x
    have hbx : ∀ ν z, (Bm y h z ∨ Bp y h ρ z) → (Bm y h (z + unit (nn l) ν) ∨ Bp y h ρ (z + unit (nn l) ν)) →
        V l ν z = moveC (U l) (A' l) ν z := fun ν z h1 h2 => by
      obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 ⟨h1, h2⟩
      exact hVU l hl ν x' hx' r0 r1
    have hf := relLog_fun_local (y := y) (μ := ρ) (h := h) hn2 hbx
    have hQ : Qlin (V l) y ρ h = Qlin (moveC (U l) (A' l)) y ρ h := by simp only [Qlin, hf]
    have hCf : (fun B' => Crem (V l) B' y ρ h) = (fun B' => Crem (moveC (U l) (A' l)) B' y ρ h) := by
      funext B'
      simp only [Crem, hQ]
      rw [congrFun hf B']
    obtain ⟨hpl, hA⟩ := hdat l hl ρ x hx q0 q1
    constructor
    · rw [hQ]
      refine (hlin ρ (U l) (hU l) (hn l) y (a₀ l) (a₁ l) ha0 ha1
        ((by linarith : a₀ l ≤ e).trans ((hec.trans hcl').trans (hclm ρ)))
        ((by linarith : a₁ l ≤ e).trans ((hec.trans hcl').trans (hclm ρ))) hpl (A' l) hA X).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have : Cl ρ * (a₀ l + a₁ l) ≤ Cm * (a₀ l + a₁ l) :=
        mul_le_mul_of_nonneg_right ((hClm ρ).trans (le_max_right _ _)) (by positivity)
      linarith only [this]
    · have hRB : ‖restrictF (B l) (InBoxB y h ρ)‖ ≤ 2 * t * (Lr ^ (nl - l))⁻¹ := by
        refine norm_restrictF_box_le (by have := hp1 (nl - l); positivity) fun ν z hb => ?_
        obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 hb
        exact hforms l hl.le ν x' hx' r0 r1
      obtain ⟨-, -, hrem⟩ := hbox ρ (U l) (hU l) (hn l) y (a₀ l) (a₁ l) ha0 ha1
        ((by linarith : a₀ l ≤ e).trans ((hec.trans hcb').trans (hcbm ρ)))
        ((by linarith : a₁ l ≤ e).trans ((hec.trans hcb').trans (hcbm ρ))) hpl (A' l) hA (B l)
      have hlt : ‖restrictF (B l) (InBoxB y h ρ)‖ < cb ρ := by
        have : 2 * t * (Lr ^ (nl - l))⁻¹ ≤ 2 * t := mul_le_of_le_one_right (mul_nonneg zero_le_two ht) (hp1 (nl - l))
        linarith only [hRB, this, htc.trans_le (hcb'.trans (hcbm ρ))]
      rw [hCf]
      refine ((hrem hlt).2 X).trans ?_
      have h1 : C3 ρ * ‖restrictF (B l) (InBoxB y h ρ)‖ ≤ C3m * (2 * t * (Lr ^ (nl - l))⁻¹) :=
        mul_le_mul (hC3m ρ) hRB (norm_nonneg _) hC3m0
      calc C3 ρ * ‖restrictF (B l) (InBoxB y h ρ)‖ * ‖restrictF X (InBoxB y h ρ)‖
          ≤ C3m * (2 * t * (Lr ^ (nl - l))⁻¹) * ‖restrictF X (InBoxB y h ρ)‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = _ := by ring
  -- the growth of the derivatives: `‖δ_l‖ ≤ S_l`
  set yv : ℕ → ℝ := fun l => if l < nl then Cm * (a₀ l + a₁ l) + 2 * C3m * t * (Lr ^ (nl - l))⁻¹ else 0 with hyv
  have hyv0 : ∀ l, 0 ≤ yv l := fun l => by
    simp only [hyv]; split_ifs with hl
    · obtain ⟨h1, h2, -⟩ := ha l hl; positivity
    · exact le_rfl
  set S : ℕ → ℝ := fun l => s₀ * ∏ m ∈ Finset.range l, (Lr + yv m) with hS
  have hS0 : ∀ l, 0 ≤ S l := fun l => mul_nonneg hs₀ (Finset.prod_nonneg fun m _ => by have := hyv0 m; positivity)
  have hδS : ∀ l, l ≤ nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
      ‖δ l ν (img h (base l) l x)‖ ≤ S l := by
    intro l
    induction l with
    | zero => intro _ ν x hx q0 q1; simpa [hS] using (h0 ν x hx q0 q1).2.2
    | succ l ih =>
      intro hl ρ x hx q0 q1
      have hll : l < nl := by omega
      have hR : ‖restrictF (δ l) (InBoxB (img h (base l) l x) h ρ)‖ ≤ S l := by
        refine norm_restrictF_box_le (hS0 l) fun ν z hb => ?_
        obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 hb
        exact ih hll.le ν x' hx' r0 r1
      obtain ⟨h1, h2⟩ := hone l hll ρ x hx q0 q1 (δ l)
      rw [(hrel l hll ρ x hx q0 q1).2.1]
      have hyl : yv l = Cm * (a₀ l + a₁ l) + 2 * C3m * t * (Lr ^ (nl - l))⁻¹ := by simp only [hyv, if_pos hll]
      have hSl : S (l + 1) = (Lr + yv l) * S l := by simp only [hS, Finset.prod_range_succ]; ring
      rw [hSl, hyl]
      obtain ⟨ha0, ha1, -⟩ := ha l hll
      have hc2 : 0 ≤ 2 * C3m * t * (Lr ^ (nl - l))⁻¹ := by positivity
      calc ‖((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (δ l) +
            fderiv ℂ (fun B' => Crem (V l) B' (img h (base l) l x) ρ h) (B l) (δ l)‖
          ≤ (Lr + Cm * (a₀ l + a₁ l)) * S l + 2 * C3m * t * (Lr ^ (nl - l))⁻¹ * S l :=
            (norm_add_le _ _).trans (add_le_add (h1.trans (mul_le_mul_of_nonneg_left hR (by positivity)))
              (h2.trans (mul_le_mul_of_nonneg_left hR hc2)))
        _ = _ := by ring
  have hsum : ∑ l ∈ Finset.range nl, yv l ≤ (Cm * e + 2 * C3m * t) / 2 := by
    have hg := geom_partial hL3 nl nl le_rfl
    simp only [Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at hg
    calc ∑ l ∈ Finset.range nl, yv l ≤ ∑ l ∈ Finset.range nl, (Cm * e + 2 * C3m * t) * (Lr ^ (nl - l))⁻¹ :=
          Finset.sum_le_sum fun l hl => by
            have hl' := Finset.mem_range.1 hl
            simp only [hyv, if_pos hl']
            have := (ha l hl').2.2
            linarith only [mul_le_mul_of_nonneg_left this hCm0]
      _ = (Cm * e + 2 * C3m * t) * ∑ l ∈ Finset.range nl, (Lr ^ (nl - l))⁻¹ := by rw [Finset.mul_sum]
      _ ≤ (Cm * e + 2 * C3m * t) * (1 / 2) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by ring
  have hCE2' : Cm * e + 2 * C3m * t ≤ 1 := hCE2
  have hS2 : ∀ l, l ≤ nl → S l ≤ 2 * Lr ^ l * s₀ := fun l hl => by
    have hprod := prod_le_exp hL0 zero_le_one yv hyv0 l
    simp only [one_mul] at hprod
    have hs : ∑ m ∈ Finset.range l, yv m ≤ ∑ m ∈ Finset.range nl, yv m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl) fun m _ _ => hyv0 m
    have hy0 : 0 ≤ (∑ m ∈ Finset.range l, yv m) / Lr := div_nonneg (Finset.sum_nonneg fun m _ => hyv0 m) hL0.le
    have hy1 : (∑ m ∈ Finset.range l, yv m) / Lr ≤ 1 / 2 := by
      rw [div_le_iff₀ hL0]; linarith only [hs, hsum, hCE2', hL3]
    have hexp := GroupMean.exp_small_le hy0 (hy1.trans (by norm_num))
    calc S l = s₀ * ∏ m ∈ Finset.range l, (Lr + yv m) := rfl
      _ ≤ s₀ * (Lr ^ l * 2) := mul_le_mul_of_nonneg_left
          (hprod.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) hs₀
      _ = 2 * Lr ^ l * s₀ := by ring
  -- the remainder: `‖δ_l - D_l‖ ≤ (8C₃t/L)Lˡσ_ls₀`
  set M := 8 * C3m * t / Lr with hM
  have hM0 : 0 ≤ M := by positivity
  have hMr : ∀ l, l ≤ nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
      ‖δ l ν (img h (base l) l x) - D l ν (img h (base l) l x)‖ ≤
        M * Lr ^ l * (∑ m ∈ Finset.range l, (Lr ^ (nl - m))⁻¹) * s₀ := by
    intro l
    induction l with
    | zero => intro _ ν x hx q0 q1; rw [(h0 ν x hx q0 q1).2.1, sub_self, norm_zero]; simp
    | succ l ih =>
      intro hl ρ x hx q0 q1
      have hll : l < nl := by omega
      set ql := (Lr ^ (nl - l))⁻¹
      set σ := ∑ m ∈ Finset.range l, (Lr ^ (nl - m))⁻¹
      have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun m _ => by positivity
      have hσ12 : σ ≤ 1 / 2 := (geom_partial hL3 nl l hll.le).trans (by have := hp1 (nl - l); linarith only [this])
      have hql0 : 0 ≤ ql := by positivity
      obtain ⟨ha0, ha1, ha2⟩ := ha l hll
      have hRr : ‖restrictF (δ l - D l) (InBoxB (img h (base l) l x) h ρ)‖ ≤ M * Lr ^ l * σ * s₀ := by
        refine norm_restrictF_box_le (by positivity) fun ν z hb => ?_
        obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 hb
        simpa only [Pi.sub_apply] using ih hll.le ν x' hx' r0 r1
      have hRδ : ‖restrictF (δ l) (InBoxB (img h (base l) l x) h ρ)‖ ≤ 2 * Lr ^ l * s₀ := by
        refine norm_restrictF_box_le (by positivity) fun ν z hb => ?_
        obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l) (base l) hx q0 q1 hb
        exact (hδS l hll.le ν x' hx' r0 r1).trans (hS2 l hll.le)
      obtain ⟨h1, -⟩ := hone l hll ρ x hx q0 q1 (δ l - D l)
      obtain ⟨-, h2⟩ := hone l hll ρ x hx q0 q1 (δ l)
      rw [(hrel l hll ρ x hx q0 q1).2.1, (hrel l hll ρ x hx q0 q1).2.2]
      have heqn : ((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (δ l) +
          fderiv ℂ (fun B' => Crem (V l) B' (img h (base l) l x) ρ h) (B l) (δ l) -
          ((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (D l) =
          ((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (δ l - D l) +
          fderiv ℂ (fun B' => Crem (V l) B' (img h (base l) l x) ρ h) (B l) (δ l) := by
        rw [map_sub, smul_sub]; abel
      rw [heqn, Finset.sum_range_succ, pow_succ]
      have hae : a₀ l + a₁ l ≤ e * ql := ha2
      have hkey : Cm * (a₀ l + a₁ l) * (M * σ) ≤ 4 * C3m * t * ql := by
        have hCe : Cm * e ≤ 1 := by linarith only [hCE2', mul_nonneg hC3m0 ht]
        calc Cm * (a₀ l + a₁ l) * (M * σ) ≤ Cm * (e * ql) * (M * (1 / 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hae hCm0) (mul_le_mul_of_nonneg_left hσ12 hM0)
                (mul_nonneg hM0 hσ0) (by positivity)
          _ = (Cm * e) * (4 * C3m * t * ql) / Lr := by rw [hM]; field_simp; ring
          _ ≤ 1 * (4 * C3m * t * ql) / Lr :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCe (by positivity)) hL0.le
          _ ≤ 4 * C3m * t * ql := by
              rw [one_mul, div_le_iff₀ hL0]
              exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC3m0) ht) hql0) (by linarith only [hL3])
      have hMLr : M * Lr = 8 * C3m * t := by rw [hM]; field_simp
      have hLl : 0 ≤ Lr ^ l := by positivity
      calc ‖((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (δ l - D l) +
            fderiv ℂ (fun B' => Crem (V l) B' (img h (base l) l x) ρ h) (B l) (δ l)‖
          ≤ (Lr + Cm * (a₀ l + a₁ l)) * (M * Lr ^ l * σ * s₀) + 2 * C3m * t * ql * (2 * Lr ^ l * s₀) :=
            (norm_add_le _ _).trans (add_le_add (h1.trans (mul_le_mul_of_nonneg_left hRr (by positivity)))
              (h2.trans (mul_le_mul_of_nonneg_left hRδ (by positivity))))
        _ = Lr ^ l * s₀ * (M * Lr * σ + Cm * (a₀ l + a₁ l) * (M * σ) + 4 * C3m * t * ql) := by ring
        _ ≤ Lr ^ l * s₀ * (M * Lr * σ + 8 * C3m * t * ql) := by
            have : 0 ≤ Lr ^ l * s₀ := by positivity
            exact mul_le_mul_of_nonneg_left (by linarith only [hkey]) this
        _ = M * (Lr ^ l * Lr) * (σ + ql) * s₀ := by rw [← hMLr]; ring
  intro ν x hx q0 q1
  refine (hMr nl le_rfl ν x hx q0 q1).trans ?_
  have hg := geom_partial hL3 nl nl le_rfl
  simp only [Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at hg
  calc M * Lr ^ nl * (∑ m ∈ Finset.range nl, (Lr ^ (nl - m))⁻¹) * s₀ ≤ M * Lr ^ nl * (1 / 2) * s₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity)) hs₀
    _ = 4 * C3m * t * (Lr ^ nl / Lr) * s₀ := by rw [hM]; field_simp; ring

end RelativeAverage
end CoreLean

end
