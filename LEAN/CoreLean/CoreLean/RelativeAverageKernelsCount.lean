/-
`lem:average-kernels` of BALABAN_CORE.tex (`0d76a9bf9596`): the kernels of the averages, the first bound.

The `ℓ¹`-sums of the proof over the bonds of the region of a level, `‖A‖_{1,l} = Σ_{b'} a_{i+l}⁴‖A(b')‖`, in the units of
the forms of the levels (`D_l = a_{i+l}A`, so that `‖A‖_{1,l} = a_{i+l}³Σ‖D_l(b')‖`). The points of a level are the
points `x ∈ Lˡℤ⁴` of the box `[-H_l, Lⁿ + H_l]⁴` with the bonds `(x, ν)` of the region (`RB`).

* `boxPts`, `mem_boxPts`, `RB`, `ell1`: the finite sums.
* `Pbox`, `box_site'`, `card_Pbox_le`: a bond of the level `l` lies in the boxes of at most `8` bonds of the level
  `l + 1` (two for each direction).
-/
module

public import CoreLean.RelativeAverageLevels
public import CoreLean.BlockAverageTransports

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

open Classical in
/-- The points of the box `[-H_l, Lⁿ + H_l]⁴`, which contains the region of the level `l`. -/
def boxPts (h nl l : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-Hw h nl l) (Lz h ^ nl + Hw h nl l)

lemma mem_boxPts {h nl l : ℕ} {μ : Fin 4} {x : Fin 4 → ℤ} (hR : Rg h nl μ l x) : x ∈ boxPts h nl l := by
  simp only [boxPts, Fintype.mem_piFinset, Finset.mem_Icc]
  intro σ
  have a := hR σ
  have hp : (0 : ℤ) ≤ Lz h ^ nl := (pow_pos (Lz_pos h) _).le
  refine ⟨a.1, a.2.trans ?_⟩
  split_ifs <;> linarith

/-- The bonds `(x, ν)` of the region of the level `l`. -/
def RB (h nl : ℕ) (μ : Fin 4) (l : ℕ) (x : Fin 4 → ℤ) (ν : Fin 4) : Prop :=
  Lat (Lz h) l x ∧ Rg h nl μ l x ∧ Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1)

open Classical in
/-- The `ℓ¹`-sum over the bonds of the region of the level `l`. -/
def ell1 (h nl : ℕ) (μ : Fin 4) (l : ℕ) (f : (Fin 4 → ℤ) → Fin 4 → ℝ) : ℝ :=
  ∑ x ∈ boxPts h nl l, ∑ ν : Fin 4, if RB h nl μ l x ν then f x ν else 0

open Classical in
lemma le_ell1 {h nl l : ℕ} {μ : Fin 4} {f : (Fin 4 → ℤ) → Fin 4 → ℝ} (hf : ∀ x ν, 0 ≤ f x ν) {x : Fin 4 → ℤ}
    {ν : Fin 4} (hb : RB h nl μ l x ν) : f x ν ≤ ell1 h nl μ l f := by
  have hx : x ∈ boxPts h nl l := mem_boxPts hb.2.1
  have hnn : ∀ y ∈ boxPts h nl l, 0 ≤ ∑ ν : Fin 4, if RB h nl μ l y ν then f y ν else 0 := fun y _ =>
    Finset.sum_nonneg fun ν _ => by split_ifs; exacts [hf y ν, le_rfl]
  calc f x ν = if RB h nl μ l x ν then f x ν else 0 := by rw [if_pos hb]
    _ ≤ ∑ ν : Fin 4, if RB h nl μ l x ν then f x ν else 0 :=
        Finset.single_le_sum (f := fun ν => if RB h nl μ l x ν then f x ν else 0)
          (fun ν _ => by split_ifs; exacts [hf x ν, le_rfl]) (Finset.mem_univ ν)
    _ ≤ ell1 h nl μ l f := Finset.single_le_sum (f := fun y => ∑ ν : Fin 4, if RB h nl μ l y ν then f y ν else 0)
          hnn hx

/-- The bond `(x', ν)` of the level `l` lies in the box of the bond `(x, ρ)` of the level `l + 1`. -/
def Pbox (h l : ℕ) (x : Fin 4 → ℤ) (ρ : Fin 4) (x' : Fin 4 → ℤ) (ν : Fin 4) : Prop :=
  ∃ m, LatticePaths.InBox (loD h) (hiD h ρ ρ) m ∧ LatticePaths.InBox (loD h) (hiD h ρ ρ) (m + Pi.single ν 1) ∧
    x' = x + Lz h ^ l • m

/-- `box_site` with the offset of the bond in the box. -/
lemma box_site' {n : ℕ} [NeZero n] {h nl l : ℕ} (hn : 4 * h + 4 ≤ n) {μ ρ : Fin 4} (y : Site n)
    {x : Fin 4 → ℤ} (hx : Lat (Lz h) (l + 1) x) (h0 : Rg h nl μ (l + 1) x)
    (h1 : Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1)) {ν : Fin 4} {z : Site n}
    (hb : BoxBond (img h y l x) h ρ ν z) :
    ∃ x', RB h nl μ l x' ν ∧ Pbox h l x ρ x' ν ∧ z = img h y l x' := by
  obtain ⟨hm, hm'⟩ := box_bond hn hb
  set m := rep (img h y l x) h z
  have hxl := CoreLean.AxialStraightLattice.lat_le hx
  refine ⟨x + Lz h ^ l • m, ⟨lat_add_smul hxl m, rg_of_bond h0 h1 hm, ?_⟩, ⟨m, hm, hm', rfl⟩, ?_⟩
  · have e : x + Lz h ^ l • m + Lz h ^ l • Pi.single ν 1 = x + Lz h ^ l • (m + Pi.single ν 1) := by
      rw [smul_add, add_assoc]
    rw [e]; exact rg_of_bond h0 h1 hm'
  · rw [← img_add y hxl, StraightExtension.ofs_rep]

/-- Two offsets of a box which differ by a multiple of `L` in every coordinate, and lie in the same half in the
direction of the bond, are equal. -/
lemma offset_eq {h : ℕ} {ρ : Fin 4} {m m' : Fin 4 → ℤ} (hm : LatticePaths.InBox (loD h) (hiD h ρ ρ) m)
    (hm' : LatticePaths.InBox (loD h) (hiD h ρ ρ) m') (hd : ∀ σ, Lz h ∣ m σ - m' σ)
    (hs : (m ρ ≤ h ↔ m' ρ ≤ h)) : m = m' := by
  funext σ
  have a := hm σ
  have b := hm' σ
  simp only [loD, hiD, or_self] at a b
  obtain ⟨k, hk⟩ := hd σ
  have hL : Lz h = 2 * h + 1 := rfl
  by_cases hσ : σ = ρ
  · subst hσ
    simp only [↓reduceIte] at a b
    by_cases h1 : m σ ≤ h
    · have h2 := hs.1 h1
      have : k = 0 := by
        rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
        · have : (2 * h + 1 : ℤ) * k ≤ -(2 * h + 1) := by nlinarith
          rw [← hL] at this; omega
        · exact hk0
        · have : (2 * h + 1 : ℤ) ≤ (2 * h + 1) * k := by nlinarith
          rw [← hL] at this; omega
      rw [this, mul_zero] at hk; omega
    · have h2 : ¬ m' σ ≤ h := fun h' => h1 (hs.2 h')
      have : k = 0 := by
        rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
        · have : (2 * h + 1 : ℤ) * k ≤ -(2 * h + 1) := by nlinarith
          rw [← hL] at this; omega
        · exact hk0
        · have : (2 * h + 1 : ℤ) ≤ (2 * h + 1) * k := by nlinarith
          rw [← hL] at this; omega
      rw [this, mul_zero] at hk; omega
  · simp only [hσ, ↓reduceIte] at a b
    have : k = 0 := by
      rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
      · have : (2 * h + 1 : ℤ) * k ≤ -(2 * h + 1) := by nlinarith
        rw [← hL] at this; omega
      · exact hk0
      · have : (2 * h + 1 : ℤ) ≤ (2 * h + 1) * k := by nlinarith
        rw [← hL] at this; omega
    rw [this, mul_zero] at hk; omega

open Classical in
/-- **A bond of the level `l` lies in the boxes of at most two bonds of the level `l + 1` in each direction.** -/
lemma card_Pbox_le (h nl l : ℕ) (μ ρ : Fin 4) (x' : Fin 4 → ℤ) (ν : Fin 4) :
    ((boxPts h nl (l + 1)).filter fun x => Lat (Lz h) (l + 1) x ∧ Pbox h l x ρ x' ν).card ≤ 2 := by
  set S := (boxPts h nl (l + 1)).filter fun x => Lat (Lz h) (l + 1) x ∧ Pbox h l x ρ x' ν
  -- the half of the box in which the bond lies
  let F : (Fin 4 → ℤ) → Bool := fun x => decide ((x' - x) ρ ≤ (h : ℤ) * Lz h ^ l)
  have hinj : Set.InjOn F S := by
    intro x hx y hy hxy
    simp only [S, Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    obtain ⟨-, hxl, m, hm, -, hxm⟩ := hx
    obtain ⟨-, hyl, m', hm', -, hym⟩ := hy
    have hQ : 0 < Lz h ^ l := pow_pos (Lz_pos h) l
    have hmx : ∀ σ, (x' - x) σ = Lz h ^ l * m σ := fun σ => by
      rw [hxm]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmy : ∀ σ, (x' - y) σ = Lz h ^ l * m' σ := fun σ => by
      rw [hym]; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hd : ∀ σ, Lz h ∣ m σ - m' σ := fun σ => by
      have e : Lz h ^ l * (m σ - m' σ) = y σ - x σ := by
        have := hmx σ; have := hmy σ; simp only [Pi.sub_apply] at *; linarith
      have hdiv : Lz h ^ (l + 1) ∣ y σ - x σ := dvd_sub (hyl σ) (hxl σ)
      rw [← e, pow_succ] at hdiv
      exact (mul_dvd_mul_iff_left hQ.ne').1 hdiv
    have hs : (m ρ ≤ h ↔ m' ρ ≤ h) := by
      have e1 : F x = decide (m ρ ≤ h) := by
        simp only [F, hmx]
        congr 1
        exact propext ⟨fun h' => by nlinarith, fun h' => by nlinarith⟩
      have e2 : F y = decide (m' ρ ≤ h) := by
        simp only [F, hmy]
        congr 1
        exact propext ⟨fun h' => by nlinarith, fun h' => by nlinarith⟩
      rw [e1, e2] at hxy
      exact decide_eq_decide.1 hxy
    have hmm := offset_eq hm hm' hd hs
    funext σ
    have := hmx σ; have := hmy σ
    simp only [Pi.sub_apply, hmm] at *
    linarith
  calc S.card ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card_of_injOn F
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
    _ = 2 := rfl


open Classical in
/-- **The sum over the boxes**: `Σ_{c'} Σ_{b' ∈ box(c')} f(b') ≤ 8Σ_{b'} f(b')`, every bond of the level `l` lying in the
boxes of at most eight bonds of the level `l + 1`. -/
lemma sum_box_le (h nl l : ℕ) (μ : Fin 4) {f : (Fin 4 → ℤ) → Fin 4 → ℝ} (hf : ∀ x ν, 0 ≤ f x ν) :
    ∑ x ∈ boxPts h nl (l + 1), ∑ ρ : Fin 4, ∑ x' ∈ boxPts h nl l, ∑ ν : Fin 4,
      (if RB h nl μ (l + 1) x ρ ∧ RB h nl μ l x' ν ∧ Pbox h l x ρ x' ν then f x' ν else 0) ≤
      8 * ell1 h nl μ l f := by
  rw [Finset.sum_comm]
  have e1 : ∀ ρ : Fin 4, ∑ x ∈ boxPts h nl (l + 1), ∑ x' ∈ boxPts h nl l, ∑ ν : Fin 4,
      (if RB h nl μ (l + 1) x ρ ∧ RB h nl μ l x' ν ∧ Pbox h l x ρ x' ν then f x' ν else 0) =
      ∑ x' ∈ boxPts h nl l, ∑ ν : Fin 4, ∑ x ∈ boxPts h nl (l + 1),
      (if RB h nl μ (l + 1) x ρ ∧ RB h nl μ l x' ν ∧ Pbox h l x ρ x' ν then f x' ν else 0) := fun ρ => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_comm]
  simp only [e1]
  rw [Finset.sum_comm]
  simp only [ell1, Finset.mul_sum]
  refine Finset.sum_le_sum fun x' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ν _ => ?_
  by_cases hb : RB h nl μ l x' ν
  · rw [if_pos hb]
    have hρ : ∀ ρ : Fin 4, ∑ x ∈ boxPts h nl (l + 1),
        (if RB h nl μ (l + 1) x ρ ∧ RB h nl μ l x' ν ∧ Pbox h l x ρ x' ν then f x' ν else 0) ≤ 2 * f x' ν := by
      intro ρ
      calc ∑ x ∈ boxPts h nl (l + 1),
            (if RB h nl μ (l + 1) x ρ ∧ RB h nl μ l x' ν ∧ Pbox h l x ρ x' ν then f x' ν else 0)
          ≤ ∑ x ∈ boxPts h nl (l + 1), (if Lat (Lz h) (l + 1) x ∧ Pbox h l x ρ x' ν then f x' ν else 0) :=
            Finset.sum_le_sum fun x _ => by
              split_ifs with h1 h2
              · exact le_rfl
              · exact absurd ⟨h1.1.1, h1.2.2⟩ h2
              · exact hf x' ν
              · exact le_rfl
        _ = ((boxPts h nl (l + 1)).filter fun x => Lat (Lz h) (l + 1) x ∧ Pbox h l x ρ x' ν).card * f x' ν := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * f x' ν := mul_le_mul_of_nonneg_right (by exact_mod_cast card_Pbox_le h nl l μ ρ x' ν) (hf x' ν)
    calc ∑ ρ : Fin 4, ∑ x ∈ boxPts h nl (l + 1),
          (if RB h nl μ (l + 1) x ρ ∧ RB h nl μ l x' ν ∧ Pbox h l x ρ x' ν then f x' ν else 0)
        ≤ ∑ _ρ : Fin 4, 2 * f x' ν := Finset.sum_le_sum fun ρ _ => hρ ρ
      _ = 8 * f x' ν := by simp; ring
  · rw [if_neg hb, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun x _ => ?_)
    rw [if_neg fun h' => hb h'.2.1]


/-- The offsets of the bonds of the lines `[x, x + c']` lie in the box of `c'`. -/
lemma line_inBox {h : ℕ} {ρ : Fin 4} (xp : Pts h) {j : ℕ} (hj : j < 2 * h + 1) :
    LatticePaths.InBox (loD h) (hiD h ρ ρ) (offP h xp + (j : ℤ) • Pi.single ρ 1) ∧
      LatticePaths.InBox (loD h) (hiD h ρ ρ) (offP h xp + (j : ℤ) • Pi.single ρ 1 + Pi.single ρ 1) := by
  have ho := offP_inM h xp
  constructor <;> intro σ <;> have := ho σ <;>
    simp only [loD, hiD, or_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] <;>
    split_ifs <;> constructor <;> push_cast <;> omega

lemma line_RB {h nl l : ℕ} {μ ρ : Fin 4} {x : Fin 4 → ℤ} (hb : RB h nl μ (l + 1) x ρ) (xp : Pts h) {j : ℕ}
    (hj : j < 2 * h + 1) : RB h nl μ l (x + Lz h ^ l • (offP h xp + (j : ℤ) • Pi.single ρ 1)) ρ := by
  obtain ⟨hx, h0, h1⟩ := hb
  obtain ⟨i0, i1⟩ := line_inBox (ρ := ρ) xp hj
  refine ⟨lat_add_smul (CoreLean.AxialStraightLattice.lat_le hx) _, rg_of_bond h0 h1 i0, ?_⟩
  have e : x + Lz h ^ l • (offP h xp + (j : ℤ) • Pi.single ρ 1) + Lz h ^ l • Pi.single ρ 1 =
      x + Lz h ^ l • (offP h xp + (j : ℤ) • Pi.single ρ 1 + Pi.single ρ 1) := by
    rw [smul_add (Lz h ^ l) _ (Pi.single ρ 1), add_assoc]
  rw [e]; exact rg_of_bond h0 h1 i1

open Classical in
/-- **The sum over the lines**: `Σ_{c'} Σ_{x ∈ B(c'₋)} Σ_{b ∈ [x, x + c']} f(b) ≤ LΣ_{b'} f(b')`, every bond of the
level `l` lying on the lines of at most `L` pairs of a bond `c'` and a point `x ∈ B(c'₋)`. -/
lemma sum_lines_le (h nl l : ℕ) (μ : Fin 4) {f : (Fin 4 → ℤ) → Fin 4 → ℝ} (hf : ∀ x ν, 0 ≤ f x ν) :
    ∑ x ∈ boxPts h nl (l + 1), ∑ ρ : Fin 4, ∑ xp : Pts h, ∑ j ∈ Finset.range (2 * h + 1),
      (if RB h nl μ (l + 1) x ρ then f (x + Lz h ^ l • (offP h xp + (j : ℤ) • Pi.single ρ 1)) ρ else 0) ≤
      ((2 * h + 1 : ℕ) : ℝ) * ell1 h nl μ l f := by
  -- for one direction and one position on the lines, the map to the bonds of the level `l` is injective
  have key : ∀ (ρ : Fin 4) (j : ℕ), j < 2 * h + 1 →
      ∑ x ∈ boxPts h nl (l + 1), ∑ xp : Pts h,
        (if RB h nl μ (l + 1) x ρ then f (x + Lz h ^ l • (offP h xp + (j : ℤ) • Pi.single ρ 1)) ρ else 0) ≤
      ∑ x' ∈ boxPts h nl l, if RB h nl μ l x' ρ then f x' ρ else 0 := by
    intro ρ j hj
    set S := (boxPts h nl (l + 1) ×ˢ (Finset.univ : Finset (Pts h))).filter fun p => RB h nl μ (l + 1) p.1 ρ
    set φ : (Fin 4 → ℤ) × Pts h → (Fin 4 → ℤ) :=
      fun p => p.1 + Lz h ^ l • (offP h p.2 + (j : ℤ) • Pi.single ρ 1)
    have hQ : 0 < Lz h ^ l := pow_pos (Lz_pos h) l
    have hinj : Set.InjOn φ S := by
      rintro ⟨x, xp⟩ hx ⟨y, yp⟩ hy hxy
      simp only [S, Finset.coe_filter, Finset.mem_product, Finset.mem_univ, and_true, Set.mem_setOf_eq] at hx hy
      have hxl := hx.2.1
      have hyl := hy.2.1
      simp only [φ] at hxy
      have hd : ∀ σ, offP h xp σ = offP h yp σ := fun σ => by
        have e := congrFun hxy σ
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
        have e' : Lz h ^ l * (offP h xp σ - offP h yp σ) = y σ - x σ := by linarith
        have hdiv : Lz h ^ (l + 1) ∣ y σ - x σ := dvd_sub (hyl σ) (hxl σ)
        rw [← e', pow_succ] at hdiv
        obtain ⟨k, hk⟩ := (mul_dvd_mul_iff_left hQ.ne').1 hdiv
        have a := offP_inM h xp σ
        have b := offP_inM h yp σ
        have hL : Lz h = 2 * h + 1 := rfl
        have : k = 0 := by
          rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
          · have : (2 * h + 1 : ℤ) * k ≤ -(2 * h + 1) := by nlinarith
            rw [← hL] at this; omega
          · exact hk0
          · have : (2 * h + 1 : ℤ) ≤ (2 * h + 1) * k := by nlinarith
            rw [← hL] at this; omega
        rw [this, mul_zero] at hk; linarith
      have hp : xp = yp := by
        funext σ
        have := hd σ
        simp only [offP] at this
        exact Fin.ext (by omega)
      subst hp
      have hxy' : x = y := by
        funext σ
        have e := congrFun hxy σ
        simp only [Pi.add_apply] at e
        linarith
      rw [hxy']
    have e1 : ∑ x ∈ boxPts h nl (l + 1), ∑ xp : Pts h,
        (if RB h nl μ (l + 1) x ρ then f (x + Lz h ^ l • (offP h xp + (j : ℤ) • Pi.single ρ 1)) ρ else 0) =
        ∑ p ∈ S, f (φ p) ρ := by
      rw [Finset.sum_filter, Finset.sum_product]
    rw [e1, ← Finset.sum_image (f := fun y => f y ρ) hinj]
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => hf y ρ
    intro y hy
    obtain ⟨⟨x, xp⟩, hp, rfl⟩ := Finset.mem_image.1 hy
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
    have hr := line_RB hp.2 xp hj
    exact Finset.mem_filter.2 ⟨mem_boxPts hr.2.1, hr⟩
  -- sum over the positions and the directions
  have e2 : ∑ x ∈ boxPts h nl (l + 1), ∑ ρ : Fin 4, ∑ xp : Pts h, ∑ j ∈ Finset.range (2 * h + 1),
      (if RB h nl μ (l + 1) x ρ then f (x + Lz h ^ l • (offP h xp + (j : ℤ) • Pi.single ρ 1)) ρ else 0) =
      ∑ ρ : Fin 4, ∑ j ∈ Finset.range (2 * h + 1), ∑ x ∈ boxPts h nl (l + 1), ∑ xp : Pts h,
      (if RB h nl μ (l + 1) x ρ then f (x + Lz h ^ l • (offP h xp + (j : ℤ) • Pi.single ρ 1)) ρ else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    calc _ = ∑ x ∈ boxPts h nl (l + 1), ∑ j ∈ Finset.range (2 * h + 1), ∑ xp : Pts h,
          (if RB h nl μ (l + 1) x ρ then f (x + Lz h ^ l • (offP h xp + (j : ℤ) • Pi.single ρ 1)) ρ else 0) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [e2]
  calc ∑ ρ : Fin 4, ∑ j ∈ Finset.range (2 * h + 1), ∑ x ∈ boxPts h nl (l + 1), ∑ xp : Pts h,
        (if RB h nl μ (l + 1) x ρ then f (x + Lz h ^ l • (offP h xp + (j : ℤ) • Pi.single ρ 1)) ρ else 0)
      ≤ ∑ ρ : Fin 4, ∑ _j ∈ Finset.range (2 * h + 1),
          ∑ x' ∈ boxPts h nl l, (if RB h nl μ l x' ρ then f x' ρ else 0) :=
        Finset.sum_le_sum fun ρ _ => Finset.sum_le_sum fun j hj => key ρ j (Finset.mem_range.1 hj)
    _ = ((2 * h + 1 : ℕ) : ℝ) * ell1 h nl μ l f := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ell1]
        rw [← Finset.mul_sum, Finset.sum_comm]


/-- **`Q₀` of a gauge field as a mean over the lines**: `‖L(Q₀(U)B)(c)‖ ≤ L⁻⁴Σ_{x ∈ B(c₋)}Σ_{b ∈ [x, x + c]}‖B(b)‖`, the
transports along the paths `Γ_b` being isometries. -/
theorem norm_Q0L_lines {n : ℕ} [NeZero n] {h : ℕ} {U : Config N n} (hU : U.IsGaugeField) (y : Site n) (μ : Fin 4)
    (B : Fin 4 → Site n → Mat) :
    ‖Q0L U y μ h B‖ ≤ (((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ *
      ∑ xp : Pts h, ∑ j ∈ Finset.range (2 * h + 1), ‖B μ (ofs y (offP h xp) + j • unit n μ)‖ := by
  simp only [Q0L, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.comp_apply, AdL_apply, evalL_apply]
  rw [norm_smul, norm_inv, norm_pow, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)) (by positivity)
  have hn0 : (0 : ℝ) < (nG h x : ℝ) := by exact_mod_cast card_ords_pos (offP h x)
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  have hs : ‖∑ Γ : Ords (offP h x), ∑ j ∈ Finset.range (2 * h + 1),
      Ad (U.hol (pathGb y μ h x Γ j)) (B μ (ofs y (offP h x) + j • unit n μ))‖ ≤
      (nG h x : ℝ) * ∑ j ∈ Finset.range (2 * h + 1), ‖B μ (ofs y (offP h x) + j • unit n μ)‖ := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ Γ : Ords (offP h x), ‖∑ j ∈ Finset.range (2 * h + 1),
        Ad (U.hol (pathGb y μ h x Γ j)) (B μ (ofs y (offP h x) + j • unit n μ))‖ ≤
        ∑ j ∈ Finset.range (2 * h + 1), ‖B μ (ofs y (offP h x) + j • unit n μ)‖ := fun Γ => by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [SupportCont.opNorm_Ad_unitary (hol_unitary' U hU _)]
    refine (Finset.sum_le_sum fun Γ _ => this Γ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (nG h x : ℝ)⁻¹ * _ ≤ (nG h x : ℝ)⁻¹ * ((nG h x : ℝ) *
        ∑ j ∈ Finset.range (2 * h + 1), ‖B μ (ofs y (offP h x) + j • unit n μ)‖) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp

/-- The sites of the lines of the bond `img x` of the level `l + 1` are the images of the points of the level `l`. -/
lemma line_site {n : ℕ} [NeZero n] {h l : ℕ} (y : Site n) {x : Fin 4 → ℤ} (hx : Lat (Lz h) l x) (ρ : Fin 4)
    (xp : Pts h) (j : ℕ) :
    ofs (img h y l x) (offP h xp) + j • unit n ρ = img h y l (x + Lz h ^ l • (offP h xp + (j : ℤ) • Pi.single ρ 1)) := by
  rw [← img_add y hx]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul, ← add_assoc, ih]
    have := ofs1 (img h y l x) (offP h xp + (j : ℤ) • Pi.single ρ 1) ρ
    rw [← this]
    congr 1
    push_cast
    rw [add_smul, one_smul, add_assoc]

open Classical in
/-- The supremum of a form over the box of a bond of the level `l + 1` is at most its `ℓ¹`-sum over the box. -/
lemma restrict_le_sum_box {n : ℕ} [NeZero n] {h nl l : ℕ} (hn : 4 * h + 4 ≤ n) {μ ρ : Fin 4} (y : Site n)
    {x : Fin 4 → ℤ} (hx : Lat (Lz h) (l + 1) x) (h0 : Rg h nl μ (l + 1) x)
    (h1 : Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1)) [DecidablePred (InBoxB (img h y l x) h ρ)]
    (B : Fin 4 → Site n → Mat) :
    ‖restrictF B (InBoxB (img h y l x) h ρ)‖ ≤
      ∑ x' ∈ boxPts h nl l, ∑ ν : Fin 4,
        (if RB h nl μ l x' ν ∧ Pbox h l x ρ x' ν then ‖B ν (img h y l x')‖ else 0) := by
  have hnn : ∀ x' ν, 0 ≤ (if RB h nl μ l x' ν ∧ Pbox h l x ρ x' ν then ‖B ν (img h y l x')‖ else 0) :=
    fun x' ν => by split_ifs; exacts [norm_nonneg _, le_rfl]
  refine norm_restrictF_box_le (Finset.sum_nonneg fun x' _ => Finset.sum_nonneg fun ν _ => hnn x' ν)
    fun ν z hb => ?_
  obtain ⟨x', hr, hp, rfl⟩ := box_site' hn y hx h0 h1 hb
  have hx' : x' ∈ boxPts h nl l := mem_boxPts hr.2.1
  calc ‖B ν (img h y l x')‖ = if RB h nl μ l x' ν ∧ Pbox h l x ρ x' ν then ‖B ν (img h y l x')‖ else 0 := by
        rw [if_pos ⟨hr, hp⟩]
    _ ≤ ∑ ν' : Fin 4, (if RB h nl μ l x' ν' ∧ Pbox h l x ρ x' ν' then ‖B ν' (img h y l x')‖ else 0) :=
        Finset.single_le_sum (f := fun ν' => if RB h nl μ l x' ν' ∧ Pbox h l x ρ x' ν' then
          ‖B ν' (img h y l x')‖ else 0) (fun ν' _ => hnn x' ν') (Finset.mem_univ ν)
    _ ≤ _ := Finset.single_le_sum (f := fun x'' => ∑ ν' : Fin 4, (if RB h nl μ l x'' ν' ∧ Pbox h l x ρ x'' ν' then
          ‖B ν' (img h y l x'')‖ else 0)) (fun x'' _ => Finset.sum_nonneg fun ν' _ => hnn x'' ν') hx'


/-- **`Q = Q₀ + E`**: `‖LQ(e^{iaA'}U)B - LQ₀(U)B‖ ≤ C(α₀ + α₁)‖B‖_{∞,box}`, from (vii) and (v) of
`prop:relative-average`. -/
theorem pert_bound (h : ℕ) (μ : Fin 4) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h + 4 ≤ n → ∀ (y : Site n)
        [DecidablePred (InBoxB y h μ)] (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
          hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
        ∀ A' : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h μ ρ z → ‖A' ρ z‖ ≤ α₁) →
        ∀ B : Fin 4 → Site n → Mat,
          ‖((2 * h + 1 : ℕ) : ℂ) • Qlin (moveC U A') y μ h B - Q0L U y μ h B‖ ≤
            C * (α₀ + α₁) * ‖restrictF B (InBoxB y h μ)‖ := by
  obtain ⟨cb, C₀, C₁, C₂, C₃, hcb, hC₀, hC₁, hC₂, hC₃, hbox⟩ := relative_average_box (N := N) h μ
  obtain ⟨c7, C₇, hc7, hC₇, h7⟩ := relative_average_vii_box (N := N) h μ
  refine ⟨min cb c7, C₀ + C₇, lt_min hcb hc7, by positivity, ?_⟩
  intro n _ U hU hn y _ α₀ α₁ hα₀ hα₁ hα₀c hα₁c hplq A' hA' B
  have hcb' : min cb c7 ≤ cb := min_le_left _ _
  have hc7' : min cb c7 ≤ c7 := min_le_right _ _
  set R := restrictF B (InBoxB y h μ)
  have hA0 : ∀ ρ z, BoxBond y h μ ρ z → ‖(0 : Fin 4 → Site n → Mat) ρ z‖ ≤ α₁ := fun ρ z _ => by
    simp only [Pi.zero_apply, norm_zero]; exact hα₁
  have hA0' : ∀ ρ z, BoxBond y h μ ρ z → ‖(0 : Fin 4 → Site n → Mat) ρ z‖ ≤ (0 : ℝ) := fun ρ z _ => by simp
  have h1 := h7 U hU hn y α₀ α₁ hα₀ hα₁ (hα₀c.trans hc7') (hα₁c.trans hc7') hplq A' 0 hA' hA0 B
  rw [moveC_zero, sub_zero] at h1
  have hRA : ‖restrictF A' (InBoxB y h μ)‖ ≤ α₁ := norm_restrictF_box_le hα₁ hA'
  obtain ⟨h2, -, -⟩ := hbox U hU hn y α₀ 0 hα₀ le_rfl (hα₀c.trans hcb') hcb.le hplq 0 hA0' B
  rw [moveC_zero, add_zero] at h2
  have e : ((2 * h + 1 : ℕ) : ℂ) • Qlin (moveC U A') y μ h B - Q0L U y μ h B =
      (((2 * h + 1 : ℕ) : ℂ) • Qlin (moveC U A') y μ h B - ((2 * h + 1 : ℕ) : ℂ) • Qlin U y μ h B) +
      (((2 * h + 1 : ℕ) : ℂ) • Qlin U y μ h B - Q0L U y μ h B) := by abel
  rw [e]
  have hR0 : 0 ≤ ‖R‖ := norm_nonneg _
  have h1' : C₇ * ‖restrictF A' (InBoxB y h μ)‖ * ‖R‖ ≤ C₇ * α₁ * ‖R‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRA hC₇) hR0
  refine (norm_add_le _ _).trans ?_
  nlinarith [mul_nonneg (mul_nonneg hC₀ hα₁) hR0, mul_nonneg (mul_nonneg hC₇ hα₀) hR0]

open Classical in
/-- **One step of the kernel bound** (the proof of `lem:average-kernels`, "One step"): under the per-level
hypotheses, the linear parts `D_{l+1} = LQ(V_l)D_l` satisfy `Σ_{c'}‖D_{l+1}(c')‖ ≤ (L⁻³ + 8C(α₀⁽ˡ⁾ + α₁⁽ˡ⁾))Σ_{b'}‖D_l(b')‖`,
the sums over the bonds of the regions: `‖Q⁽ˡ⁾A‖_{1,l+1} ≤ (1 + 8L³C(α₀⁽ˡ⁾ + α₁⁽ˡ⁾))‖A‖_{1,l}`. -/
theorem kernel_step_active (h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, l < nl → 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U V : ∀ l, Config N (nn l))
      (A' D : ∀ l, Fin 4 → Site (nn l) → Mat) (a₀ a₁ : ℕ → ℝ),
      (∀ l, U l |>.IsGaugeField) →
      (∀ l, l < nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        V l ν (img h (base l) l x) = moveC (U l) (A' l) ν (img h (base l) l x)) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        (∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
          hs (((plaq (U l) μ' ν' z : GLN) : Mat) - 1) ≤ a₀ l) ∧
        (∀ ν z, BoxBond (img h (base l) l x) h ρ ν z → ‖A' l ν z‖ ≤ a₁ l)) →
      (∀ l, l < nl → 0 ≤ a₀ l ∧ 0 ≤ a₁ l ∧ a₀ l ≤ c ∧ a₁ l ≤ c) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        D (l + 1) ρ (img h (base (l + 1)) (l + 1) x) =
          ((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (D l)) →
      ∀ l, l < nl →
        ell1 h nl μ (l + 1) (fun x ν => ‖D (l + 1) ν (img h (base (l + 1)) (l + 1) x)‖) ≤
          ((((2 * h + 1 : ℕ) : ℝ) ^ 3)⁻¹ + 8 * C * (a₀ l + a₁ l)) *
            ell1 h nl μ l (fun x ν => ‖D l ν (img h (base l) l x)‖) := by
  choose cp Cp hcp hCp hpert using fun ρ : Fin 4 => pert_bound (N := N) h ρ
  set c := Finset.univ.inf' Finset.univ_nonempty cp
  set C := Finset.univ.sup' Finset.univ_nonempty Cp
  have hc0 : 0 < c := (Finset.lt_inf'_iff _).2 fun ρ _ => hcp ρ
  have hcle : ∀ ρ, c ≤ cp ρ := fun ρ => Finset.inf'_le _ (Finset.mem_univ ρ)
  have hCle : ∀ ρ, Cp ρ ≤ C := fun ρ => Finset.le_sup' _ (Finset.mem_univ ρ)
  have hC0 : 0 ≤ C := (hCp 0).trans (hCle 0)
  refine ⟨c, C, hc0, hC0, ?_⟩
  intro nl μ nn _ hn base U V A' D a₀ a₁ hU hVU hdat ha hD l hl
  have hn2 : 4 * h + 2 ≤ nn l := by have := hn l hl; omega
  obtain ⟨ha0, ha1, ha0c, ha1c⟩ := ha l hl
  set f : (Fin 4 → ℤ) → Fin 4 → ℝ := fun x ν => ‖D l ν (img h (base l) l x)‖ with hf
  have hf0 : ∀ x ν, 0 ≤ f x ν := fun x ν => norm_nonneg _
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLr
  have hL0 : 0 < Lr := by positivity
  set α := a₀ l + a₁ l
  -- the bound at one bond of the level `l + 1`
  have hbond : ∀ x ρ, (if RB h nl μ (l + 1) x ρ then ‖D (l + 1) ρ (img h (base (l + 1)) (l + 1) x)‖ else 0) ≤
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
        obtain ⟨x', hx', r0, r1, rfl⟩ := box_site (hn l hl) (base l) hx q0 q1 ⟨h1, h2⟩
        exact hVU l hl ν x' hx' r0 r1
      have hQ : Qlin (V l) y ρ h = Qlin (moveC (U l) (A' l)) y ρ h := by
        simp only [Qlin, relLog_fun_local (y := y) (μ := ρ) (h := h) hn2 hbox]
      obtain ⟨hpl, hA⟩ := hdat l hl ρ x hx q0 q1
      have hp := hpert ρ (U l) (hU l) (hn l hl) y (a₀ l) (a₁ l) ha0 ha1 (ha0c.trans (hcle ρ)) (ha1c.trans (hcle ρ))
        hpl (A' l) hA (D l)
      have hq := norm_Q0L_lines (h := h) (hU l) y ρ (D l)
      have hR := restrict_le_sum_box (nl := nl) (μ := μ) (hn l hl) (base l) hx q0 q1 (D l)
      have hxl := CoreLean.AxialStraightLattice.lat_le hx
      have hlines : ∑ xp : Pts h, ∑ j ∈ Finset.range (2 * h + 1),
          ‖D l ρ (ofs y (offP h xp) + j • unit (nn l) ρ)‖ =
          ∑ xp : Pts h, ∑ j ∈ Finset.range (2 * h + 1), f (x + Lz h ^ l • (offP h xp + (j : ℤ) • Pi.single ρ 1)) ρ := by
        refine Finset.sum_congr rfl fun xp _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [hf, y, line_site (base l) hxl ρ xp j]
      rw [hD l hl ρ x hx q0 q1, hQ]
      have e : ((2 * h + 1 : ℕ) : ℂ) • Qlin (moveC (U l) (A' l)) y ρ h (D l) =
          Q0L (U l) y ρ h (D l) + (((2 * h + 1 : ℕ) : ℂ) • Qlin (moveC (U l) (A' l)) y ρ h (D l) -
            Q0L (U l) y ρ h (D l)) := by abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [← hlines]; exact hq
      · refine hp.trans ?_
        have hCα : Cp ρ * α ≤ C * α := mul_le_mul_of_nonneg_right (hCle ρ) (by positivity)
        calc Cp ρ * α * ‖restrictF (D l) (InBoxB y h ρ)‖ ≤ C * α * ‖restrictF (D l) (InBoxB y h ρ)‖ :=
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
  have hsum : ell1 h nl μ (l + 1) (fun x ν => ‖D (l + 1) ν (img h (base (l + 1)) (l + 1) x)‖) ≤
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
/-- Version with a bound on the whole sequence of levels. -/
theorem kernel_step (h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U V : ∀ l, Config N (nn l))
      (A' D : ∀ l, Fin 4 → Site (nn l) → Mat) (a₀ a₁ : ℕ → ℝ),
      (∀ l, U l |>.IsGaugeField) →
      (∀ l, l < nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        V l ν (img h (base l) l x) = moveC (U l) (A' l) ν (img h (base l) l x)) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        (∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
          hs (((plaq (U l) μ' ν' z : GLN) : Mat) - 1) ≤ a₀ l) ∧
        (∀ ν z, BoxBond (img h (base l) l x) h ρ ν z → ‖A' l ν z‖ ≤ a₁ l)) →
      (∀ l, l < nl → 0 ≤ a₀ l ∧ 0 ≤ a₁ l ∧ a₀ l ≤ c ∧ a₁ l ≤ c) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        D (l + 1) ρ (img h (base (l + 1)) (l + 1) x) =
          ((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (D l)) →
      ∀ l, l < nl →
        ell1 h nl μ (l + 1) (fun x ν => ‖D (l + 1) ν (img h (base (l + 1)) (l + 1) x)‖) ≤
          ((((2 * h + 1 : ℕ) : ℝ) ^ 3)⁻¹ + 8 * C * (a₀ l + a₁ l)) *
            ell1 h nl μ l (fun x ν => ‖D l ν (img h (base l) l x)‖) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := kernel_step_active (N := N) h
  refine ⟨c, C, hc, hC, ?_⟩
  intro nl μ nn _ hn
  exact hbound nl μ nn (fun l _ => hn l)


open Classical in
/-- **`lem:average-kernels`, the first bound**: under the per-level hypotheses with the data of the level `l` at most
`eL^{-(n-l)}`, `e ≤ c`, `8L³Ce ≤ 1`, the linear parts `D_{l+1} = LQ(V_l)D_l` satisfy
`Σ_{c'}‖D_n(c')‖ ≤ 2L^{-3n}Σ_{b'}‖D_0(b')‖`; for `D_0` supported on one bond `b`, `‖D_n(c)‖ ≤ 2L^{-3n}‖D_0(b)‖`, that is
`‖(Q_n(𝐔)A₁)(c)‖ ≤ 2(a_i/a_j)⁴‖A₁(b)‖` (`C_Q = 2`). -/
theorem average_kernels_i_active (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, l < nl → 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U V : ∀ l, Config N (nn l))
      (A' D : ∀ l, Fin 4 → Site (nn l) → Mat) (a₀ a₁ : ℕ → ℝ) (e : ℝ),
      (∀ l, U l |>.IsGaugeField) →
      (∀ l, l < nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        V l ν (img h (base l) l x) = moveC (U l) (A' l) ν (img h (base l) l x)) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        (∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
          hs (((plaq (U l) μ' ν' z : GLN) : Mat) - 1) ≤ a₀ l) ∧
        (∀ ν z, BoxBond (img h (base l) l x) h ρ ν z → ‖A' l ν z‖ ≤ a₁ l)) →
      (∀ l, l < nl → 0 ≤ a₀ l ∧ 0 ≤ a₁ l ∧ a₀ l + a₁ l ≤ e * ((((2 * h + 1 : ℕ) : ℝ)) ^ (nl - l))⁻¹) →
      0 ≤ e → e ≤ c → 8 * (((2 * h + 1 : ℕ) : ℝ)) ^ 3 * C * e ≤ 1 →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        D (l + 1) ρ (img h (base (l + 1)) (l + 1) x) =
          ((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (D l)) →
      ell1 h nl μ nl (fun x ν => ‖D nl ν (img h (base nl) nl x)‖) ≤
        2 * ((((2 * h + 1 : ℕ) : ℝ) ^ 3)⁻¹) ^ nl * ell1 h nl μ 0 (fun x ν => ‖D 0 ν (img h (base 0) 0 x)‖) := by
  obtain ⟨c, C, hc, hC, hks⟩ := kernel_step_active (N := N) h
  refine ⟨c, C, hc, hC, ?_⟩
  intro nl μ nn _ hn base U V A' D a₀ a₁ e hU hVU hdat ha he hec hCe hD
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hLr
  have hL3 : 3 ≤ Lr := by rw [hLr]; push_cast; have : (1 : ℝ) ≤ h := by exact_mod_cast hh
                          linarith
  have hL0 : 0 < Lr := by linarith
  set q : ℝ := (Lr ^ 3)⁻¹ with hq
  have hq0 : 0 < q := by positivity
  have hp1 : ∀ m, (Lr ^ m)⁻¹ ≤ 1 := fun m => inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  set x : ℕ → ℝ := fun l => if l < nl then a₀ l + a₁ l else 0 with hx
  have hx0 : ∀ l, 0 ≤ x l := fun l => by
    simp only [hx]; split_ifs with hl
    · obtain ⟨h1, h2, -⟩ := ha l hl; linarith
    · exact le_rfl
  have hstep := hks nl μ nn hn base U V A' D a₀ a₁ hU hVU hdat
    (fun l hl => by
      obtain ⟨h1, h2, h3⟩ := ha l hl
      have : e * (Lr ^ (nl - l))⁻¹ ≤ e := by have := hp1 (nl - l); nlinarith
      exact ⟨h1, h2, by linarith, by linarith⟩) hD
  set E : ℕ → ℝ := fun l => ell1 h nl μ l (fun x ν => ‖D l ν (img h (base l) l x)‖) with hE
  have hE0 : ∀ l, 0 ≤ E l := fun l => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs; exacts [norm_nonneg _, le_rfl]
  -- the iteration
  have hit : ∀ l, l ≤ nl → E l ≤ (∏ m ∈ Finset.range l, (q + 8 * C * x m)) * E 0 := by
    intro l
    induction l with
    | zero => intro _; simp
    | succ l ih =>
      intro hl
      have hll : l < nl := by omega
      have h1 := hstep l hll
      have hxl : x l = a₀ l + a₁ l := by simp only [hx, if_pos hll]
      rw [Finset.prod_range_succ, hxl]
      calc E (l + 1) ≤ (q + 8 * C * (a₀ l + a₁ l)) * E l := h1
        _ ≤ (q + 8 * C * (a₀ l + a₁ l)) * ((∏ m ∈ Finset.range l, (q + 8 * C * x m)) * E 0) :=
            mul_le_mul_of_nonneg_left (ih hll.le) (by have := hx0 l; rw [hxl] at this; positivity)
        _ = _ := by ring
  -- the product
  have hprod := prod_le_exp hq0 (by positivity : (0 : ℝ) ≤ 8 * C) x hx0 nl
  have hsum : ∑ l ∈ Finset.range nl, x l ≤ e / 2 := by
    have hg := geom_partial hL3 nl nl le_rfl
    simp only [Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at hg
    calc ∑ l ∈ Finset.range nl, x l ≤ ∑ l ∈ Finset.range nl, e * (Lr ^ (nl - l))⁻¹ :=
          Finset.sum_le_sum fun l hl => by
            simp only [hx, if_pos (Finset.mem_range.1 hl)]; exact (ha l (Finset.mem_range.1 hl)).2.2
      _ = e * ∑ l ∈ Finset.range nl, (Lr ^ (nl - l))⁻¹ := by rw [Finset.mul_sum]
      _ ≤ e * (1 / 2) := mul_le_mul_of_nonneg_left hg he
      _ = e / 2 := by ring
  have hexp : Real.exp (8 * C * (∑ l ∈ Finset.range nl, x l) / q) ≤ 2 := by
    have hy0 : 0 ≤ 8 * C * (∑ l ∈ Finset.range nl, x l) / q :=
      div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => hx0 l)) hq0.le
    have hy1 : 8 * C * (∑ l ∈ Finset.range nl, x l) / q ≤ 1 / 2 := by
      rw [hq, div_inv_eq_mul]
      have h8 : 0 ≤ 8 * C := by positivity
      have := mul_le_mul_of_nonneg_left hsum h8
      have hL3' : 0 ≤ Lr ^ 3 := by positivity
      calc 8 * C * (∑ l ∈ Finset.range nl, x l) * Lr ^ 3 ≤ 8 * C * (e / 2) * Lr ^ 3 :=
            mul_le_mul_of_nonneg_right this hL3'
        _ = (8 * Lr ^ 3 * C * e) / 2 := by ring
        _ ≤ 1 / 2 := by linarith
    have := GroupMean.exp_small_le hy0 (hy1.trans (by norm_num))
    linarith
  calc E nl ≤ (∏ m ∈ Finset.range nl, (q + 8 * C * x m)) * E 0 := hit nl le_rfl
    _ ≤ (q ^ nl * 2) * E 0 :=
        mul_le_mul_of_nonneg_right (hprod.trans (mul_le_mul_of_nonneg_left hexp (by positivity))) (hE0 0)
    _ = 2 * q ^ nl * E 0 := by ring

open Classical in
/-- Version with a bound on the whole sequence of levels. -/
theorem average_kernels_i (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U V : ∀ l, Config N (nn l))
      (A' D : ∀ l, Fin 4 → Site (nn l) → Mat) (a₀ a₁ : ℕ → ℝ) (e : ℝ),
      (∀ l, U l |>.IsGaugeField) →
      (∀ l, l < nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        V l ν (img h (base l) l x) = moveC (U l) (A' l) ν (img h (base l) l x)) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        (∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
          hs (((plaq (U l) μ' ν' z : GLN) : Mat) - 1) ≤ a₀ l) ∧
        (∀ ν z, BoxBond (img h (base l) l x) h ρ ν z → ‖A' l ν z‖ ≤ a₁ l)) →
      (∀ l, l < nl → 0 ≤ a₀ l ∧ 0 ≤ a₁ l ∧ a₀ l + a₁ l ≤ e * ((((2 * h + 1 : ℕ) : ℝ)) ^ (nl - l))⁻¹) →
      0 ≤ e → e ≤ c → 8 * (((2 * h + 1 : ℕ) : ℝ)) ^ 3 * C * e ≤ 1 →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        D (l + 1) ρ (img h (base (l + 1)) (l + 1) x) =
          ((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (D l)) →
      ell1 h nl μ nl (fun x ν => ‖D nl ν (img h (base nl) nl x)‖) ≤
        2 * ((((2 * h + 1 : ℕ) : ℝ) ^ 3)⁻¹) ^ nl * ell1 h nl μ 0 (fun x ν => ‖D 0 ν (img h (base 0) 0 x)‖) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := average_kernels_i_active (N := N) h hh
  refine ⟨c, C, hc, hC, ?_⟩
  intro nl μ nn _ hn
  exact hbound nl μ nn (fun l _ => hn l)

open Classical in
/-- The `ℓ¹`-sum of a form supported on one bond of the region is its value there. -/
lemma ell1_single {h nl l : ℕ} {μ : Fin 4} {f : (Fin 4 → ℤ) → Fin 4 → ℝ} {x₀ : Fin 4 → ℤ} {ν₀ : Fin 4}
    (hb : RB h nl μ l x₀ ν₀) (hf : ∀ x ν, RB h nl μ l x ν → (x, ν) ≠ (x₀, ν₀) → f x ν = 0) :
    ell1 h nl μ l f = f x₀ ν₀ := by
  simp only [ell1]
  rw [Finset.sum_eq_single x₀]
  · rw [Finset.sum_eq_single ν₀]
    · rw [if_pos hb]
    · intro ν _ hν
      split_ifs with h'
      · exact hf x₀ ν h' (by simp [hν])
      · rfl
    · intro h'; exact absurd (Finset.mem_univ ν₀) h'
  · intro x _ hx
    refine Finset.sum_eq_zero fun ν _ => ?_
    split_ifs with h'
    · exact hf x ν h' (by simp [hx])
    · rfl
  · intro h'; exact absurd (mem_boxPts hb.2.1) h'

/-- **`lem:average-kernels`, the first bound at a single bond**: if `D_0 = A₁` vanishes on the bonds of the region
other than `b`, then `‖D_n(c)‖ ≤ 2L^{-3n}‖A₁(b)‖` at every bond `c` of the region of the last level. -/
theorem average_kernels_i_single (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (nl : ℕ) (μ : Fin 4) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (U V : ∀ l, Config N (nn l))
      (A' D : ∀ l, Fin 4 → Site (nn l) → Mat) (a₀ a₁ : ℕ → ℝ) (e : ℝ) (x₀ : Fin 4 → ℤ) (ν₀ : Fin 4),
      (∀ l, U l |>.IsGaugeField) →
      (∀ l, l < nl → ∀ ν x, Lat (Lz h) l x → Rg h nl μ l x → Rg h nl μ l (x + Lz h ^ l • Pi.single ν 1) →
        V l ν (img h (base l) l x) = moveC (U l) (A' l) ν (img h (base l) l x)) →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        (∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h ρ ρ)) μ' ν' z →
          hs (((plaq (U l) μ' ν' z : GLN) : Mat) - 1) ≤ a₀ l) ∧
        (∀ ν z, BoxBond (img h (base l) l x) h ρ ν z → ‖A' l ν z‖ ≤ a₁ l)) →
      (∀ l, l < nl → 0 ≤ a₀ l ∧ 0 ≤ a₁ l ∧ a₀ l + a₁ l ≤ e * ((((2 * h + 1 : ℕ) : ℝ)) ^ (nl - l))⁻¹) →
      0 ≤ e → e ≤ c → 8 * (((2 * h + 1 : ℕ) : ℝ)) ^ 3 * C * e ≤ 1 →
      (∀ l, l < nl → ∀ ρ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single ρ 1) →
        D (l + 1) ρ (img h (base (l + 1)) (l + 1) x) =
          ((2 * h + 1 : ℕ) : ℂ) • Qlin (V l) (img h (base l) l x) ρ h (D l)) →
      RB h nl μ 0 x₀ ν₀ →
      (∀ x ν, RB h nl μ 0 x ν → (x, ν) ≠ (x₀, ν₀) → D 0 ν (img h (base 0) 0 x) = 0) →
      ∀ x ρ, RB h nl μ nl x ρ →
        ‖D nl ρ (img h (base nl) nl x)‖ ≤
          2 * ((((2 * h + 1 : ℕ) : ℝ) ^ 3)⁻¹) ^ nl * ‖D 0 ν₀ (img h (base 0) 0 x₀)‖ := by
  obtain ⟨c, C, hc, hC, hk⟩ := average_kernels_i (N := N) h hh
  refine ⟨c, C, hc, hC, ?_⟩
  intro nl μ nn _ hn base U V A' D a₀ a₁ e x₀ ν₀ hU hVU hdat ha he hec hCe hD hb0 hsupp x ρ hb
  have hkb := hk nl μ nn hn base U V A' D a₀ a₁ e hU hVU hdat ha he hec hCe hD
  have he1 : ell1 h nl μ 0 (fun x ν => ‖D 0 ν (img h (base 0) 0 x)‖) = ‖D 0 ν₀ (img h (base 0) 0 x₀)‖ :=
    ell1_single (f := fun x ν => ‖D 0 ν (img h (base 0) 0 x)‖) hb0 fun x ν hb hne => by
      show ‖D 0 ν (img h (base 0) 0 x)‖ = 0
      rw [hsupp x ν hb hne, norm_zero]
  have hle : ‖D nl ρ (img h (base nl) nl x)‖ ≤ ell1 h nl μ nl (fun x ν => ‖D nl ν (img h (base nl) nl x)‖) :=
    le_ell1 (f := fun x ν => ‖D nl ν (img h (base nl) nl x)‖) (fun x ν => norm_nonneg _) hb
  rw [he1] at hkb
  exact hle.trans hkb

end RelativeAverage
end CoreLean

end
