module

public import CoreLean.SA0
public import CoreLean.GridReal
public import CoreLean.LADivMap
public import CoreLean.LACoverBoxGeom

@[expose] public section

/-! # The boxes of the condition (i) and their gauges under a grid map

BALABAN_CORE.tex, proof of `prop:activity-locality`, "The pairs": "A box whose image lies in `X` is connected and therefore
lies in one of them, on which the covering map is injective; likewise a box whose image lies in `τ(X)` lies in a
translate of `X̃ + v` ... Hence the translation by `v` maps the boxes of (i) for `X` in `X̃` onto those for `τ(X)` in
`X̃ + v`, the cubes of the preimage of `π_{n+1}` onto those of `π'_{n+1}`, the coordinates of `v` being multiples of
`Ma_{n+1}`, and the lifts of the real part of `q` and of a gauge of a box to those of `τ_*q`."

Let `X`, `X'` be unions of cubes of a side `(2h + 1)a₀` whose fine sites correspond under `τ`, those of `X` in `X̂`, and
let `w = L^{m_M + j}` be the side of the cells of the boxes, in both settings. Let `B'` be a box whose image lies in
`X'`. The first cell's centre `x'₀ = wf'` of `B'` reduces to a site `τ(y₀)` of `X'`; `y₀` lies on the lattice of the
spacing `w` because its image does (the hypothesis `hlat`, which follows from `def:grid-maps`). Every site of `B'` is
`x'₀ + u` with `|u| ≤ 20Lw`, less than half of both periods; it reduces to `τ(y₀) + u = τ(y₀ + u)`, and `y₀ + u` lies
in `X` (`GridMap.ofs_mem_image_iff`, `GridMap.map_ofs`). So with `c = f' − y₀/w` the box `B = B' − c` (`CoverGridBox.shift`)
has its fine sites `x' − wc` reducing into `X`, onto the sites of `B'` under `τ` (`box_corr`); its image lies in `X`
(`pairBox_pull`, by `coverBox_sub_iff`); and a gauge of `B` with a form, composed with the translation by `wc`, is a
gauge of `B'` for the transported configuration with the same bounds (`boxGauge_push`, `boxGaugeG_push`).
* `CoverGridBox.shift`, `mem_fineSites_shift`, `reduce_add_val`, `reduce_add`, `box_corr`, `pairBox_pull`,
  `gauge_parts`, `boxGauge_push`, `boxGaugeG_push`, `boxes_push`, `boxesG_push`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths RetainedGauge
  RetainedVariational SequenceOperators

/-- The box translated by `c` cells. -/
def _root_.CoreLean.RetainedGauge.CoverGridBox.shift (B : CoverGridBox) (c : CoverSite) : CoverGridBox := ⟨B.firstCell + c, B.cells, B.cells_pos⟩

lemma mem_fineSites_shift (B : CoverGridBox) (c : CoverSite) (w m : ℕ) (x : CoverSite) :
    x ∈ (B.shift c).fineSites w m ↔ (x - (w : ℤ) • c) ∈ B.fineSites w m := by
  simp only [CoverGridBox.fineSites, CoverGridBox.shift, mem_setOf_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  refine forall_congr' fun μ => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The box with the directions permuted. -/
def _root_.CoreLean.RetainedGauge.CoverGridBox.perm (σ : Equiv.Perm (Fin 4)) (B : CoverGridBox) : CoverGridBox :=
  ⟨B.firstCell ∘ σ, B.cells ∘ σ, fun μ => B.cells_pos (σ μ)⟩

lemma mem_fineSites_perm (σ : Equiv.Perm (Fin 4)) (B : CoverGridBox) (w m : ℕ) (x : CoverSite) :
    x ∘ σ ∈ (B.perm σ).fineSites w m ↔ x ∈ B.fineSites w m :=
  σ.forall_congr_right (q := fun μ => (w : ℤ) * B.firstCell μ - (w / 2 : ℕ) - m ≤ x μ ∧
    x μ ≤ (w : ℤ) * (B.firstCell μ + B.cells μ - 1) + (w / 2 : ℕ) + m)

lemma boxSide_perm (σ : Equiv.Perm (Fin 4)) (S : SeqDom) (j : ℕ) (B : CoverGridBox) :
    boxSide S j (B.perm σ) = boxSide S j B := by
  have h : Finset.univ.sup (B.cells ∘ σ) = Finset.univ.sup B.cells := by
    conv_rhs => rw [← Finset.map_univ_equiv σ, Finset.sup_map]
    rfl
  exact congrArg (fun a : ℕ => (a : ℝ) * gridSide S (S.L ^ S.mM) j) h

/-- The reduction of `val(y) + u` is `y` shifted by `u`. -/
lemma reduce_add_val {M : ℕ} [NeZero M] (y : Site M) (u : CoverSite) :
    reduceCover M (fun μ => ((y μ).val : ℤ) + u μ) = ofs y u := by
  funext μ
  simp only [reduceCover, ofs, Pi.add_apply]
  push_cast
  rw [ZMod.natCast_zmod_val]

/-- The reduction of `x + u` is the reduction of `x` shifted by `u`. -/
lemma reduce_add {M : ℕ} [NeZero M] (x u : CoverSite) : reduceCover M (x + u) = ofs (reduceCover M x) u := by
  funext μ
  simp only [reduceCover, ofs, Pi.add_apply]
  push_cast
  ring

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N]

/-- **The sites of a box whose image lies in `X'` are the images of the sites of a translated box in `X`** (see the
module documentation). -/
theorem box_corr {h : ℕ} {C' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hC' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T'))
    {X : Set (Tor (ellT G.T.L G.T.mT))} (hXX : fineSet G.T X ⊆ G.X)
    (hXX' : G.τ.map '' fineSet G.T X =
      fineSet G.T' (cubesOf G.T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') C'))
    {w : ℕ} (hwo : Odd w) (hwN' : w ∣ SequenceAverages.N0 G.T')
    (hlat : ∀ y ∈ G.X, (∀ μ, w ∣ (G.τ.map y μ).val) → ∀ μ, w ∣ (y μ).val)
    (B' : CoverGridBox)
    (hB' : ∀ z ∈ minimalOrbitCoverBox (SequenceAverages.a0 G.T') B' w 0, minimalOrbitCoverProjection G.T' z ∈
      cubesOf G.T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') C') :
    ∃ c : CoverSite, ∀ x' ∈ B'.fineSites w 0,
      reduceCover (SequenceAverages.N0 G.T) (x' ∘ G.τ.σ - (w : ℤ) • c) ∈ fineSet G.T X ∧
        G.τ.map (reduceCover (SequenceAverages.N0 G.T) (x' ∘ G.τ.σ - (w : ℤ) • c)) =
          reduceCover (SequenceAverages.N0 G.T') x' := by
  have hX' := (coverBox_sub_iff G.T' hC' B' hwo).1 hB'
  obtain ⟨k, rfl⟩ := hwo
  have hk2 : (2 * k + 1) / 2 = k := by omega
  -- the centre of the first cell
  set x₀ : CoverSite := fun μ => ((2 * k + 1 : ℕ) : ℤ) * B'.firstCell μ with hx₀
  have hx₀B : x₀ ∈ B'.fineSites (2 * k + 1) 0 := fun μ => by
    simp only [hx₀, hk2]
    have := B'.cells_pos μ
    have hc : (0 : ℤ) ≤ ((2 * k + 1 : ℕ) : ℤ) * ((B'.cells μ : ℤ) - 1) := mul_nonneg (by positivity) (by omega)
    have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    constructor <;> push_cast at hc ⊢ <;> linarith only [hc, hk0]
  have hy₀' : reduceCover (SequenceAverages.N0 G.T') x₀ ∈
      fineSet G.T' (cubesOf G.T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') C') := hX' x₀ hx₀B
  rw [← hXX'] at hy₀'
  obtain ⟨y₀, hy₀X, hy₀e⟩ := hy₀'
  -- `y₀` lies on the lattice of the spacing `w`
  have hlat' : ∀ μ, (2 * k + 1) ∣ (G.τ.map y₀ μ).val := fun μ => by
    rw [hy₀e]
    have e : ((reduceCover (SequenceAverages.N0 G.T') x₀ μ).val : ℤ) = x₀ μ % (SequenceAverages.N0 G.T' : ℤ) :=
      ZMod.val_intCast _
    have hd : ((2 * k + 1 : ℕ) : ℤ) ∣ x₀ μ % (SequenceAverages.N0 G.T' : ℤ) :=
      by
        rw [Int.emod_def]
        exact dvd_sub ⟨B'.firstCell μ, rfl⟩ (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hwN') _)
    rw [← e] at hd
    exact Int.natCast_dvd_natCast.1 hd
  have hdy := hlat y₀ (hXX hy₀X) hlat'
  refine ⟨fun μ => B'.firstCell (G.τ.σ μ) - (((y₀ μ).val / (2 * k + 1) : ℕ) : ℤ), fun x' hx' => ?_⟩
  -- the offset from the centre of the first cell
  set u : CoverSite := x' - x₀ with hu
  have hwpos : (0 : ℤ) < ((2 * k + 1 : ℕ) : ℤ) := by positivity
  -- the offsets of the sites of the box, along unit steps in the box
  have hstep : ∀ (m : ℕ) (u : CoverSite), (∑ ν, (u ν).natAbs) ≤ m → x₀ + u ∈ B'.fineSites (2 * k + 1) 0 →
      ofs y₀ (u ∘ G.τ.σ) ∈ fineSet G.T X ∧ G.τ.map (ofs y₀ (u ∘ G.τ.σ)) = ofs (G.τ.map y₀) u := by
    intro m
    induction m with
    | zero =>
      intro u hu0 _
      have h0 : u = 0 := funext fun ν =>
        Int.natAbs_eq_zero.1 (Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hu0) ν (Finset.mem_univ ν))
      rw [h0, show (0 : CoverSite) ∘ G.τ.σ = 0 from rfl, GridMaps.ofs_zero, GridMaps.ofs_zero]
      exact ⟨hy₀X, rfl⟩
    | succ m ih =>
      intro u hum huB
      by_cases h0 : u = 0
      · rw [h0, show (0 : CoverSite) ∘ G.τ.σ = 0 from rfl, GridMaps.ofs_zero, GridMaps.ofs_zero]
        exact ⟨hy₀X, rfl⟩
      obtain ⟨μ, hμ⟩ := Function.ne_iff.1 h0
      have hμ' : u μ ≠ 0 := hμ
      obtain ⟨s, hs, hs0, hs1⟩ : ∃ s : ℤ, |s| = 1 ∧ (u μ - s).natAbs < (u μ).natAbs ∧
          (0 ≤ u μ - s ∧ u μ - s ≤ u μ ∨ u μ ≤ u μ - s ∧ u μ - s ≤ 0) := by
        rcases lt_or_gt_of_ne hμ' with h | h
        · exact ⟨-1, by norm_num, by omega, Or.inr (by omega)⟩
        · exact ⟨1, by norm_num, by omega, Or.inl (by omega)⟩
      set u₁ : CoverSite := u - Pi.single μ s with hu₁
      have e1 : u₁ μ = u μ - s := by simp [hu₁]
      have e2 : ∀ ν, ν ≠ μ → u₁ ν = u ν := fun ν hν => by simp [hu₁, hν]
      have hlt : (∑ ν, (u₁ ν).natAbs) < ∑ ν, (u ν).natAbs := by
        refine Finset.sum_lt_sum (fun ν _ => ?_) ⟨μ, Finset.mem_univ μ, by rw [e1]; exact hs0⟩
        by_cases hν : ν = μ
        · rw [hν, e1]; exact hs0.le
        · rw [e2 ν hν]
      have hB₁ : x₀ + u₁ ∈ B'.fineSites (2 * k + 1) 0 := fun ν => by
        by_cases hν : ν = μ
        · have h1 := huB μ
          have h2 := hx₀B μ
          rw [Pi.add_apply] at h1
          rw [hν, Pi.add_apply, e1]
          rcases hs1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · exact ⟨h2.1.trans (le_add_of_nonneg_right a1), (add_le_add le_rfl a2).trans h1.2⟩
          · exact ⟨h1.1.trans (add_le_add le_rfl a1), (add_le_of_nonpos_right a2).trans h2.2⟩
        · have h1 := huB ν
          rw [Pi.add_apply] at h1 ⊢
          rw [e2 ν hν]; exact h1
      obtain ⟨hm, he⟩ := ih u₁ (by omega) hB₁
      obtain ⟨κ, hκ⟩ := G.τ.σ.surjective μ
      have hsg' : (Pi.single κ s : Fin 4 → ℤ) ∘ G.τ.σ.symm = Pi.single μ s := by rw [single_comp_symm, hκ]
      have hsg : (Pi.single μ s : Fin 4 → ℤ) ∘ G.τ.σ = Pi.single κ s := by
        rw [← hsg', Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      have hu : u = u₁ + Pi.single μ s := by rw [hu₁, sub_add_cancel]
      have hN : ∀ i, 2 * |(Pi.single κ s : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T : ℤ) ∧
          2 * |(Pi.single κ s : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by
        have h := G.single_smallN κ i
        have e : |(Pi.single κ s : Fin 4 → ℤ) i| = |(Pi.single κ 1 : Fin 4 → ℤ) i| := by
          by_cases hi : i = κ
          · rw [hi, Pi.single_eq_same, Pi.single_eq_same, hs, abs_one]
          · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi]
        rw [e]; exact h
      have hred : reduceCover (SequenceAverages.N0 G.T') (x₀ + u) = ofs (G.τ.map y₀) u := by
        rw [reduce_add, hy₀e]
      have hmem : ofs (G.τ.map (ofs y₀ (u₁ ∘ G.τ.σ))) (Pi.single μ s) ∈ G.τ.map '' fineSet G.T X := by
        rw [he, GridMaps.ofs_ofs, ← hu, hXX', ← hred]; exact hX' _ huB
      have hmemX := (G.τ.ofs_mem_image_iff hXX (hXX hm) (fun i => (hN i).1) fun i => (hN i).2).1 (by rw [hsg']; exact hmem)
      have hcomp : (u₁ + (Pi.single μ s : Fin 4 → ℤ)) ∘ G.τ.σ = u₁ ∘ G.τ.σ + Pi.single κ s := by rw [← hsg]; rfl
      rw [hu, hcomp, ← GridMaps.ofs_ofs, ← GridMaps.ofs_ofs]
      exact ⟨hmemX, (G.τ.map_ofs (hXX hm) (hXX hmemX) (fun i => (hN i).1) fun i => (hN i).2).trans (by
        rw [hsg', he])⟩
  have hx'u : x' = x₀ + u := by simp only [hu]; abel
  obtain ⟨hmemX, hmap⟩ := hstep _ u le_rfl (by rw [← hx'u]; exact hx')
  -- the site `x' − wc` is `val(y₀) + u`
  have hsite : x' ∘ G.τ.σ - ((2 * k + 1 : ℕ) : ℤ) • (fun μ => B'.firstCell (G.τ.σ μ) - (((y₀ μ).val / (2 * k + 1) : ℕ) : ℤ)) =
      fun μ => ((y₀ μ).val : ℤ) + (u ∘ G.τ.σ) μ := by
    funext μ
    have hv : (((y₀ μ).val / (2 * k + 1) : ℕ) : ℤ) * ((2 * k + 1 : ℕ) : ℤ) = ((y₀ μ).val : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel (hdy μ)
    simp only [hu, hx₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    linarith [hv]
  rw [hsite, reduce_add_val]
  exact ⟨hmemX, by rw [hmap, hx'u, reduce_add, hy₀e]⟩

/-- The sites of the translated box and the translation. -/
lemma shift_mem (σ : Equiv.Perm (Fin 4)) {B' : CoverGridBox} {c : CoverSite} {w : ℕ} {x' : CoverSite}
    (hx' : x' ∈ B'.fineSites w 0) : x' ∘ σ - (w : ℤ) • c ∈ ((B'.perm σ).shift (-c)).fineSites w 0 := by
  rw [mem_fineSites_shift]
  have e : x' ∘ σ - (w : ℤ) • c - (w : ℤ) • (-c) = x' ∘ σ := by rw [smul_neg]; abel
  rw [e]; exact (mem_fineSites_perm σ B' w 0 x').2 hx'

lemma shift_add_unit (σ : Equiv.Perm (Fin 4)) (x' c : CoverSite) (w : ℤ) (μ : Fin 4) :
    (x' + coverUnit (σ μ)) ∘ σ - w • c = x' ∘ σ - w • c + coverUnit μ := by
  have e : (x' + coverUnit (σ μ)) ∘ σ = x' ∘ σ + coverUnit μ := by
    funext ν
    simp only [coverUnit, Function.comp_apply, Pi.add_apply, Pi.single_apply, σ.injective.eq_iff]
  rw [e]; abel

/-- **The conditions of a gauge of the translated box, read at the box of the image** (the gauge and the form composed
with the translation by `wc`). -/
theorem gauge_parts {GG : GaugeGroup N} {X : Set (Tor (ellT G.T.L G.T.mT))} {j : ℕ} (B' : CoverGridBox)
    (c : CoverSite) (hw' : boxWidth G.S' j = boxWidth G.S j)
    (hcorr : ∀ x' ∈ B'.fineSites (boxWidth G.S j) 0,
      reduceCover (SequenceAverages.N0 G.T) (x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c) ∈ fineSet G.T X ∧
        G.τ.map (reduceCover (SequenceAverages.N0 G.T) (x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c)) =
          reduceCover (SequenceAverages.N0 G.T') x')
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (hU : ∀ μ y, y ∈ bondsOf (fineSet G.T X) μ → U' (G.τ.σ μ) (G.τ.map y) = U μ y) {K : ℝ}
    (v : CoverSite → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Fin 4 → CoverSite → Matrix (Fin N) (Fin N) ℂ)
    (h1 : ∀ x ∈ ((B'.perm G.τ.σ).shift (-c)).fineSites (boxWidth G.S j) 0, v x ∈ GG.carrier)
    (h2 : ∀ μ x, x ∈ ((B'.perm G.τ.σ).shift (-c)).fineSites (boxWidth G.S j) 0 →
      x + coverUnit μ ∈ ((B'.perm G.τ.σ).shift (-c)).fineSites (boxWidth G.S j) 0 →
      v x * U μ (reduceCover (SequenceAverages.N0 G.S) x) * (v (x + coverUnit μ))⁻¹ =
        expU (Complex.I • ((SequenceAverages.a0 G.S : ℂ) • A μ x)))
    (h3 : ∀ μ x, x ∈ ((B'.perm G.τ.σ).shift (-c)).fineSites (boxWidth G.S j) 0 →
      x + coverUnit μ ∈ ((B'.perm G.τ.σ).shift (-c)).fineSites (boxWidth G.S j) 0 → sp G.S.L G.S.k j * ‖A μ x‖ ≤ K)
    (h4 : ∀ μ ν x, x ∈ ((B'.perm G.τ.σ).shift (-c)).fineSites (boxWidth G.S j) 0 →
      x + coverUnit μ ∈ ((B'.perm G.τ.σ).shift (-c)).fineSites (boxWidth G.S j) 0 →
      x + coverUnit ν ∈ ((B'.perm G.τ.σ).shift (-c)).fineSites (boxWidth G.S j) 0 →
      x + coverUnit μ + coverUnit ν ∈ ((B'.perm G.τ.σ).shift (-c)).fineSites (boxWidth G.S j) 0 →
      sp G.S.L G.S.k j ^ 2 * ‖((SequenceAverages.a0 G.S : ℂ))⁻¹ • (A ν (x + coverUnit μ) - A ν x)‖ ≤ K) :
    (∀ x' ∈ B'.fineSites (boxWidth G.S' j) 0, v (x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c) ∈ GG.carrier) ∧
    (∀ μ x', x' ∈ B'.fineSites (boxWidth G.S' j) 0 → x' + coverUnit (G.τ.σ μ) ∈ B'.fineSites (boxWidth G.S' j) 0 →
      x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c ∈ ((B'.perm G.τ.σ).shift (-c)).fineSites (boxWidth G.S j) 0 ∧
      x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c + coverUnit μ ∈ ((B'.perm G.τ.σ).shift (-c)).fineSites (boxWidth G.S j) 0) ∧
    (∀ μ x', x' ∈ B'.fineSites (boxWidth G.S' j) 0 → x' + coverUnit (G.τ.σ μ) ∈ B'.fineSites (boxWidth G.S' j) 0 →
      v (x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c) * U' (G.τ.σ μ) (reduceCover (SequenceAverages.N0 G.S') x') *
        (v ((x' + coverUnit (G.τ.σ μ)) ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c))⁻¹ =
          expU (Complex.I • ((SequenceAverages.a0 G.S' : ℂ) • A μ (x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c)))) ∧
    (∀ μ x', x' ∈ B'.fineSites (boxWidth G.S' j) 0 → x' + coverUnit (G.τ.σ μ) ∈ B'.fineSites (boxWidth G.S' j) 0 →
      sp G.S'.L G.S'.k j * ‖A μ (x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c)‖ ≤ K) ∧
    (∀ μ ν x', x' ∈ B'.fineSites (boxWidth G.S' j) 0 → x' + coverUnit (G.τ.σ μ) ∈ B'.fineSites (boxWidth G.S' j) 0 →
      x' + coverUnit (G.τ.σ ν) ∈ B'.fineSites (boxWidth G.S' j) 0 →
      x' + coverUnit (G.τ.σ μ) + coverUnit (G.τ.σ ν) ∈ B'.fineSites (boxWidth G.S' j) 0 →
      sp G.S'.L G.S'.k j ^ 2 * ‖((SequenceAverages.a0 G.S' : ℂ))⁻¹ •
        (A ν ((x' + coverUnit (G.τ.σ μ)) ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c) - A ν (x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c))‖ ≤ K) := by
  have hsp : sp G.S'.L G.S'.k j = sp G.S.L G.S.k j := by rw [G.hL, G.hk]
  have ha0 : SequenceAverages.a0 G.S' = SequenceAverages.a0 G.S := a0_eq_real
  have cv : ∀ x', x' ∈ B'.fineSites (boxWidth G.S' j) 0 → x' ∈ B'.fineSites (boxWidth G.S j) 0 :=
    fun x' hx => hw' ▸ hx
  have hval : ∀ μ x', x' ∈ B'.fineSites (boxWidth G.S j) 0 → x' + coverUnit (G.τ.σ μ) ∈ B'.fineSites (boxWidth G.S j) 0 →
      U' (G.τ.σ μ) (reduceCover (SequenceAverages.N0 G.T') x') =
        U μ (reduceCover (SequenceAverages.N0 G.T) (x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c)) := fun μ x' hx hxe => by
    obtain ⟨a1, a2⟩ := hcorr x' hx
    obtain ⟨b1, -⟩ := hcorr _ hxe
    rw [shift_add_unit G.τ.σ, reduce_add] at b1
    have hb : reduceCover (SequenceAverages.N0 G.T) (x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c) ∈ bondsOf (fineSet G.T X) μ := by
      refine ⟨a1, ?_⟩
      rw [add_unit_eq_ofs]
      exact b1
    rw [← a2, hU μ _ hb]
  refine ⟨fun x' hx => h1 _ (shift_mem G.τ.σ (cv x' hx)), fun μ x' hx hxe => ⟨shift_mem G.τ.σ (cv x' hx), by
      rw [← shift_add_unit G.τ.σ]; exact shift_mem G.τ.σ (cv _ hxe)⟩, fun μ x' hx hxe => ?_, fun μ x' hx hxe => ?_,
    fun μ ν x' hx hxe hxe' hxe'' => ?_⟩
  · have := h2 μ _ (shift_mem G.τ.σ (cv x' hx)) (by rw [← shift_add_unit G.τ.σ]; exact shift_mem G.τ.σ (cv _ hxe))
    rw [← shift_add_unit G.τ.σ] at this
    rw [show U' (G.τ.σ μ) (reduceCover (SequenceAverages.N0 G.S') x') =
      U μ (reduceCover (SequenceAverages.N0 G.T) (x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c)) from
        hval μ x' (cv x' hx) (cv _ hxe), ha0]
    exact this
  · rw [hsp]
    exact h3 μ _ (shift_mem G.τ.σ (cv x' hx)) (by rw [← shift_add_unit G.τ.σ]; exact shift_mem G.τ.σ (cv _ hxe))
  · rw [hsp, ha0, shift_add_unit G.τ.σ]
    exact h4 μ ν _ (shift_mem G.τ.σ (cv x' hx)) (by rw [← shift_add_unit G.τ.σ]; exact shift_mem G.τ.σ (cv _ hxe))
      (by rw [← shift_add_unit G.τ.σ]; exact shift_mem G.τ.σ (cv _ hxe'))
      (by rw [← shift_add_unit G.τ.σ, ← shift_add_unit G.τ.σ]; exact shift_mem G.τ.σ (cv _ hxe''))

/-- **A gauge of the translated box gives a gauge of the box of the image** (see the module documentation). -/
theorem boxGauge_push {GG : GaugeGroup N} {X : Set (Tor (ellT G.T.L G.T.mT))} {j : ℕ} (B' : CoverGridBox)
    (c : CoverSite) (hw' : boxWidth G.S' j = boxWidth G.S j)
    (hcorr : ∀ x' ∈ B'.fineSites (boxWidth G.S j) 0,
      reduceCover (SequenceAverages.N0 G.T) (x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c) ∈ fineSet G.T X ∧
        G.τ.map (reduceCover (SequenceAverages.N0 G.T) (x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c)) =
          reduceCover (SequenceAverages.N0 G.T') x')
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (hU : ∀ μ y, y ∈ bondsOf (fineSet G.T X) μ → U' (G.τ.σ μ) (G.τ.map y) = U μ y) {K : ℝ}
    (hB : BoxGauge (G := GG) G.S U j ((B'.perm G.τ.σ).shift (-c)) K) : BoxGauge (G := GG) G.S' U' j B' K := by
  obtain ⟨v, A, h1, h2, h3, h4⟩ := hB
  obtain ⟨g1, -, g2, g3, g4⟩ := gauge_parts B' c hw' hcorr hU v A h1 h2 h3 h4
  exact ⟨fun x' => v (x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c), fun μ x' => A (G.τ.σ.symm μ) (x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c), g1,
    fun μ x' hx hxe => by
      obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
      simpa only [Equiv.symm_apply_apply] using g2 μ x' hx hxe,
    fun μ x' hx hxe => by
      obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
      simpa only [Equiv.symm_apply_apply] using g3 μ x' hx hxe,
    fun μ ν x' hx hxe hxe' hxe'' => by
      obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
      obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν
      simpa only [Equiv.symm_apply_apply] using g4 μ ν x' hx hxe hxe' hxe''⟩

/-- **A gauge with a form in `𝔤` of the translated box gives one of the box of the image.** -/
theorem boxGaugeG_push {GG : GaugeGroup N} {X : Set (Tor (ellT G.T.L G.T.mT))} {j : ℕ} (B' : CoverGridBox)
    (c : CoverSite) (hw' : boxWidth G.S' j = boxWidth G.S j)
    (hcorr : ∀ x' ∈ B'.fineSites (boxWidth G.S j) 0,
      reduceCover (SequenceAverages.N0 G.T) (x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c) ∈ fineSet G.T X ∧
        G.τ.map (reduceCover (SequenceAverages.N0 G.T) (x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c)) =
          reduceCover (SequenceAverages.N0 G.T') x')
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (hU : ∀ μ y, y ∈ bondsOf (fineSet G.T X) μ → U' (G.τ.σ μ) (G.τ.map y) = U μ y) {K : ℝ}
    (hB : WalkFamilies.BoxGaugeG GG G.S U j ((B'.perm G.τ.σ).shift (-c)) K) : WalkFamilies.BoxGaugeG GG G.S' U' j B' K := by
  obtain ⟨v, A, h1, h0, h2, h3, h4⟩ := hB
  obtain ⟨g1, gm, g2, g3, g4⟩ := gauge_parts B' c hw' hcorr hU v A h1 h2 h3 h4
  exact ⟨fun x' => v (x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c), fun μ x' => A (G.τ.σ.symm μ) (x' ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c), g1,
    fun μ x' hx hxe => by
      obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
      simpa only [Equiv.symm_apply_apply] using h0 μ _ (gm μ x' hx hxe).1 (gm μ x' hx hxe).2,
    fun μ x' hx hxe => by
      obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
      simpa only [Equiv.symm_apply_apply] using g2 μ x' hx hxe,
    fun μ x' hx hxe => by
      obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
      simpa only [Equiv.symm_apply_apply] using g3 μ x' hx hxe,
    fun μ ν x' hx hxe hxe' hxe'' => by
      obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
      obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν
      simpa only [Equiv.symm_apply_apply] using g4 μ ν x' hx hxe hxe' hxe''⟩

/-- **The boxes of the condition (i) of the image and their gauges** (see the module documentation): every box of
`X'` is the translate of a box of `X`, whose gauge, translated, is a gauge of the box of `X'` with the same bound. -/
theorem boxes_push {GG : GaugeGroup N} {h : ℕ} {C : Set (Tor (ellT G.T.L G.T.mT))}
    {C' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T))
    (hC' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T'))
    {X : Set (Tor (ellT G.T.L G.T.mT))} {X' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hXc : X = cubesOf G.T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) C)
    (hXc' : X' = cubesOf G.T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') C')
    (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X') {j : ℕ}
    (hw' : boxWidth G.S' j = boxWidth G.S j) (hwo : Odd (boxWidth G.S j))
    (hwN' : boxWidth G.S j ∣ SequenceAverages.N0 G.T')
    (hlat : ∀ y ∈ G.X, (∀ μ, boxWidth G.S j ∣ (G.τ.map y μ).val) → ∀ μ, boxWidth G.S j ∣ (y μ).val)
    (hside : ∀ B, boxSide G.S' j B = boxSide G.S j B)
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (hU : ∀ μ y, y ∈ bondsOf (fineSet G.T X) μ → U' (G.τ.σ μ) (G.τ.map y) = U μ y) (Br Br' α₀ : ℝ) (hBr : Br' = Br)
    (hboxes : ∀ B : CoverGridBox, PairBox G.S X j B →
      BoxGauge (G := GG) G.S U j B (boxSide G.S j B / sp G.S.L G.S.k j * Br * α₀)) :
    ∀ B' : CoverGridBox, PairBox G.S' X' j B' →
      BoxGauge (G := GG) G.S' U' j B' (boxSide G.S' j B' / sp G.S'.L G.S'.k j * Br' * α₀) := by
  intro B' hB'
  have hsp : sp G.S'.L G.S'.k j = sp G.S.L G.S.k j := by rw [G.hL, G.hk]
  subst hXc hXc'
  have hB'2 : ∀ z ∈ minimalOrbitCoverBox (SequenceAverages.a0 G.T') B' (boxWidth G.S j) 0,
      minimalOrbitCoverProjection G.T' z ∈ cubesOf G.T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') C' := by
    have := hB'.2
    rw [hw'] at this
    exact this
  have hL' : G.S'.L = G.S.L := G.hL
  obtain ⟨c, hc⟩ := box_corr hC' hXX hXX' hwo hwN' hlat B' hB'2
  -- the translated box is a box of `X`
  have hB : PairBox G.S (cubesOf G.T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) C) j ((B'.perm G.τ.σ).shift (-c)) := by
    refine ⟨fun μ => by have := hB'.1 (G.τ.σ μ); rw [hL'] at this; exact this, ?_⟩
    refine (coverBox_sub_iff G.T hC ((B'.perm G.τ.σ).shift (-c)) hwo).2 fun x hx => ?_
    rw [mem_fineSites_shift] at hx
    have hx2 : (x - (boxWidth G.S j : ℤ) • (-c)) ∘ G.τ.σ.symm ∈ B'.fineSites (boxWidth G.S j) 0 :=
      (mem_fineSites_perm G.τ.σ B' _ 0 _).1 (by
        rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]; exact hx)
    have e : ((x - (boxWidth G.S j : ℤ) • (-c)) ∘ G.τ.σ.symm) ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c = x := by
      rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, smul_neg]; abel
    have := (hc _ hx2).1
    rw [e] at this
    exact this
  have hg := boxGauge_push (GG := GG) B' c hw' hc hU (hboxes _ hB)
  have hs : boxSide G.S j ((B'.perm G.τ.σ).shift (-c)) = boxSide G.S j B' := boxSide_perm G.τ.σ G.S j B'
  rw [hs] at hg
  rw [hside, hsp, hBr]
  exact hg

/-- **The boxes of the condition (i) of the image and their gauges with forms in `𝔤`.** -/
theorem boxesG_push {GG : GaugeGroup N} {h : ℕ} {C : Set (Tor (ellT G.T.L G.T.mT))}
    {C' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T))
    (hC' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T'))
    {X : Set (Tor (ellT G.T.L G.T.mT))} {X' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hXc : X = cubesOf G.T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) C)
    (hXc' : X' = cubesOf G.T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') C')
    (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X') {j : ℕ}
    (hw' : boxWidth G.S' j = boxWidth G.S j) (hwo : Odd (boxWidth G.S j))
    (hwN' : boxWidth G.S j ∣ SequenceAverages.N0 G.T')
    (hlat : ∀ y ∈ G.X, (∀ μ, boxWidth G.S j ∣ (G.τ.map y μ).val) → ∀ μ, boxWidth G.S j ∣ (y μ).val)
    (hside : ∀ B, boxSide G.S' j B = boxSide G.S j B)
    {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    (hU : ∀ μ y, y ∈ bondsOf (fineSet G.T X) μ → U' (G.τ.σ μ) (G.τ.map y) = U μ y) (Br Br' α₀ : ℝ) (hBr : Br' = Br)
    (hboxes : ∀ B : CoverGridBox, PairBox G.S X j B →
      WalkFamilies.BoxGaugeG GG G.S U j B (boxSide G.S j B / sp G.S.L G.S.k j * Br * α₀)) :
    ∀ B' : CoverGridBox, PairBox G.S' X' j B' →
      WalkFamilies.BoxGaugeG GG G.S' U' j B' (boxSide G.S' j B' / sp G.S'.L G.S'.k j * Br' * α₀) := by
  intro B' hB'
  have hsp : sp G.S'.L G.S'.k j = sp G.S.L G.S.k j := by rw [G.hL, G.hk]
  subst hXc hXc'
  have hB'2 : ∀ z ∈ minimalOrbitCoverBox (SequenceAverages.a0 G.T') B' (boxWidth G.S j) 0,
      minimalOrbitCoverProjection G.T' z ∈ cubesOf G.T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') C' := by
    have := hB'.2
    rw [hw'] at this
    exact this
  have hL' : G.S'.L = G.S.L := G.hL
  obtain ⟨c, hc⟩ := box_corr hC' hXX hXX' hwo hwN' hlat B' hB'2
  have hB : PairBox G.S (cubesOf G.T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) C) j ((B'.perm G.τ.σ).shift (-c)) := by
    refine ⟨fun μ => by have := hB'.1 (G.τ.σ μ); rw [hL'] at this; exact this, ?_⟩
    refine (coverBox_sub_iff G.T hC ((B'.perm G.τ.σ).shift (-c)) hwo).2 fun x hx => ?_
    rw [mem_fineSites_shift] at hx
    have hx2 : (x - (boxWidth G.S j : ℤ) • (-c)) ∘ G.τ.σ.symm ∈ B'.fineSites (boxWidth G.S j) 0 :=
      (mem_fineSites_perm G.τ.σ B' _ 0 _).1 (by
        rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]; exact hx)
    have e : ((x - (boxWidth G.S j : ℤ) • (-c)) ∘ G.τ.σ.symm) ∘ G.τ.σ - (boxWidth G.S j : ℤ) • c = x := by
      rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, smul_neg]; abel
    have := (hc _ hx2).1
    rw [e] at this
    exact this
  have hg := boxGaugeG_push (GG := GG) B' c hw' hc hU (hboxes _ hB)
  have hs : boxSide G.S j ((B'.perm G.τ.σ).shift (-c)) = boxSide G.S j B' := boxSide_perm G.τ.σ G.S j B'
  rw [hs] at hg
  rw [hside, hsp, hBr]
  exact hg

end WGrid

end GridMaps
end CoreLean
