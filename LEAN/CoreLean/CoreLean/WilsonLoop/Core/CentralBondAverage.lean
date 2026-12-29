module

public import CoreLean.WilsonLoop.Core.BlockAverageLocality
public import CoreLean.WilsonLoop.Core.CentralBondEquation
public import CoreLean.WilsonLoop.Core.UnitAverageBondBridge
public import CoreLean.WilsonLoop.Lattice.Form1SupNorm

/-!
# The central bond is determined by the average

Core `lem:central-bond`: let `U` and `Ũ` be gauge fields which are equal on the bonds of the two
blocks of a bond `c` of the coarse lattice, other than the central bond `b_0` of `c`.  If the loops
of `c` for `Ũ` are small, and `M(U)(c) M(Ũ)(c)⁻¹` is close to `1`, then `U(b_0) Ũ(b_0)⁻¹` is close
to `1`, with a bound linear in `‖M(U)(c) M(Ũ)(c)⁻¹ - 1‖`.  The value `U(b_0)` is not assumed to be
close to `Ũ(b_0)`.

The path `[c]` goes once through `b_0`, so that `U([c]) = k Ũ([c])` with `k` conjugate to
`U(b_0) Ũ(b_0)⁻¹`.  A loop `ℓ_c(x, Γ, Γ')` with `x` off the line through `c_-` in the direction of
`c` contains `b_0` in its last part `[c]⁻¹` only, so that `U(ℓ) = Ũ(ℓ) k⁻¹`; for `x` on this line
all paths of the loop run on the line, and the holonomy is `1` for every field.  The line has `L`
points of the block, and the others carry the weight `1 - L⁻³`.  The rest is the equation of the
central bond (`GaugeGroup.IsLogRadius.exists_norm_sub_one_le_of_meanLog`,
`Core/CentralBondEquation.lean`) with `q = L⁻³`.

## Main statements

* `CoreLean.Average.exists_norm_sub_one_le_of_avg`: the equation of the central bond, for the
  averages of two families of transports.
* `CoreLean.Config.EqOffBZero.hol_segZ`: `U([c]) = k Ũ([c])`.
* `CoreLean.Config.EqOffBZero.hol_lpathZ`: `U(ℓ) = Ũ(ℓ) k⁻¹` for the loops off the line.
* `CoreLean.Config.hol_lpathZ_eq_one_of_line`: the loops on the line are trivial.
* `CoreLean.Config.exists_norm_bZero_sub_one_le`: `lem:central-bond` for configurations with values
  in `G` and upstream's average `AverageHolo.avgG`.
* `CoreLean.WilsonLoop.exists_norm_unitCentralBond_sub_one_le`: `lem:central-bond`.

## Implementation notes

* **The loops on the line** (a slip in the Core's proof, not in the statement).  The Core says that
  for every `x ≠ c_-` the loop contains `b_0` in `[c]⁻¹` only.  For the `L - 1` other points `x` of
  the block on the line through `c_-` in the direction of `c` the path `[x, x + c]` contains `b_0`
  as well; the loops of these points are trivial, as those of `x = c_-`.  This is where the weight
  `w = 1 - L⁻³` of the Core comes from.  The later formulas of the proof have `L⁻⁴` in the place of
  `1 - w = L⁻³`.  With `L⁻³` the proof gives the bound `π L³ ϱ`, which is proved here and is
  stronger than the `π L⁴ ϱ` of the Core.
* The statement asks the two fields to agree on the bonds with both ends in the two blocks of `c`
  (`Form1.bondsIn (blockPair L c.1 c.2)`); the Core's fields live on these bonds.

## References

* Core (`BALABAN_CORE.tex`), `lem:central-bond`, `def:block-paths`, `def:average`,
  `def:step-setting`(ii).
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The equation for the averages of two families of transports -/

namespace Average

variable {ι : Type*} {P P' : ι → Type*} [∀ x, Fintype (P x)] [∀ x, Fintype (P' x)]

/-- The index set of the loops `(x, Γ, Γ')` of the points `x` of a set `s`. -/
def loopsOver (s : Finset ι) : Finset (Σ x, P x × P' x) := s.sigma fun _ ↦ Finset.univ

@[simp]
theorem mem_loopsOver {s : Finset ι} {i : Σ x, P x × P' x} : i ∈ loopsOver s ↔ i.1 ∈ s := by
  simp [loopsOver]

variable [Fintype ι]

variable (P P') in
/-- The weight `(|ι| |P x| |P' x|)⁻¹` of the loops of the point `x` in `eq:average-exponent`, as a
real number: upstream's `Average.wt` has it as a complex number (`GaugeGroup.wt_eq`). -/
def realWt (x : ι) : ℝ := ((Fintype.card ι : ℝ) * Fintype.card (P x) * Fintype.card (P' x))⁻¹

theorem realWt_nonneg (x : ι) : 0 ≤ realWt P P' x := by unfold realWt; positivity

/-- The weights of the loops of the points of `s` have the sum `|s|/|ι|`. -/
theorem sum_realWt [∀ x, Nonempty (P x)] [∀ x, Nonempty (P' x)] (s : Finset ι) :
    ∑ i ∈ loopsOver (P := P) (P' := P') s, realWt P P' i.1 = s.card / Fintype.card ι := by
  rw [loopsOver, Finset.sum_sigma, div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h₁ : (Fintype.card (P x) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h₂ : (Fintype.card (P' x) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  change ∑ _ : P x × P' x, realWt P P' x = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, realWt]
  field_simp

/-- **`β_c` as a mean over the nontrivial loops**: if the loops of the points off `s` are `1`, the
exponent `β_c` of `eq:average-exponent` is the mean of the logarithms over the loops of the points
of `s`. -/
theorem beta_logU_eq_meanLog {s : Finset ι} {g : ∀ x, P x → GLN} {h : ι → GLN}
    {g' : ∀ x, P' x → GLN} {k : GLN} (hs : ∀ x ∉ s, ∀ Γ Γ', loop g h g' k x Γ Γ' = 1) :
    beta logU g h g' k =
      meanLog (loopsOver s) (fun i ↦ realWt P P' i.1)
        fun i ↦ loop g h g' k i.1 i.2.1 i.2.2 := by
  rw [meanLog, loopsOver, Finset.sum_sigma, beta]
  refine (Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun x _ ↦ ?_)
  · simp only [hs x hx, logU_one, smul_zero, Finset.sum_const_zero]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Γ _ ↦ Finset.sum_congr rfl fun Γ' _ ↦ ?_
    rw [GaugeGroup.wt_eq, Complex.coe_smul]
    rfl

/-- **The equation of the central bond for two averages** (Core, `lem:central-bond`): for
`0 < q` there is a number `c > 0` with the following property.  Consider two families of
transports in `G`, with the straight transports `κ k` and `k`, whose loops are related by
`ℓ = ℓ̃ κ⁻¹` at the points of a set `s` with `|s|/|ι| = 1 - q` and are `1` at the others.  If the
loops of the second family are within `c` of `1`, and `D = M M̃⁻¹` for the two averages has
`‖D - 1‖ ≤ c`, then `‖κ - 1‖ ≤ (π/q) ‖D - 1‖`. -/
theorem exists_norm_sub_one_le_of_avg {G : GaugeGroup N} {r : ℝ} (hr : G.IsLogRadius r) {q : ℝ}
    (hq : 0 < q) :
    ∃ c > 0, c ≤ r ∧ ∀ {ι : Type*} [Fintype ι] {P P' : ι → Type*} [∀ x, Fintype (P x)]
      [∀ x, Fintype (P' x)] [∀ x, Nonempty (P x)] [∀ x, Nonempty (P' x)] (s : Finset ι)
      (g g₂ : ∀ x, P x → GLN) (h h₂ : ι → GLN) (g' g₂' : ∀ x, P' x → GLN) (κ k : GLN),
      (s.card : ℝ) / Fintype.card ι = 1 - q → κ ∈ G.carrier →
      (∀ x Γ Γ', loop g₂ h₂ g₂' k x Γ Γ' ∈ G.carrier) →
      (∀ x Γ Γ', InBall c (loop g₂ h₂ g₂' k x Γ Γ')) →
      (∀ x ∈ s, ∀ Γ Γ', loop g h g' (κ * k) x Γ Γ' = loop g₂ h₂ g₂' k x Γ Γ' * κ⁻¹) →
      (∀ x ∉ s, ∀ Γ Γ', loop g h g' (κ * k) x Γ Γ' = 1) →
      (∀ x ∉ s, ∀ Γ Γ', loop g₂ h₂ g₂' k x Γ Γ' = 1) →
      ‖((avg (InBall r) logU g h g' (κ * k) * (avg (InBall r) logU g₂ h₂ g₂' k)⁻¹ : GLN) : Mat)
          - 1‖ ≤ c →
      ‖(κ : Mat) - 1‖ ≤ Real.pi / q *
        ‖((avg (InBall r) logU g h g' (κ * k) * (avg (InBall r) logU g₂ h₂ g₂' k)⁻¹ : GLN) : Mat)
          - 1‖ := by
  obtain ⟨c, hc₀, hcr, H⟩ := hr.exists_norm_sub_one_le_of_meanLog hq
  refine ⟨c, hc₀, hcr, ?_⟩
  intro ι _ P P' _ _ _ _ s g g₂ h h₂ g' g₂' κ k hs hκ hG hc hl h1 h1₂ hD
  -- the factor `M` of the first average
  set M : GLN := avg (InBall r) logU g h g' (κ * k) * k⁻¹ with hMdef
  have hβ₂ := beta_logU_eq_meanLog h1₂
  have hβ : beta logU g h g' (κ * k) =
      meanLog (loopsOver s) (fun i ↦ realWt P P' i.1)
        fun i ↦ loop g₂ h₂ g₂' k i.1 i.2.1 i.2.2 * κ⁻¹ := by
    rw [beta_logU_eq_meanLog h1]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [hl i.1 (mem_loopsOver.1 hi)]
  have hav₂ : avg (InBall r) logU g₂ h₂ g₂' k = expU (Complex.I • beta logU g₂ h₂ g₂' k) * k :=
    ite_eq_left fun x Γ Γ' ↦ (hc x Γ Γ').trans hcr
  have e : avg (InBall r) logU g h g' (κ * k) * (avg (InBall r) logU g₂ h₂ g₂' k)⁻¹ =
      M * (expU (Complex.I • beta logU g₂ h₂ g₂' k))⁻¹ := by
    rw [hav₂, hMdef]; group
  -- the loops of the first family lie in the ball if those over `s` do
  have hball : (∀ x Γ Γ', InBall r (loop g h g' (κ * k) x Γ Γ')) ↔
      ∀ i ∈ loopsOver s, InBall r (loop g₂ h₂ g₂' k i.1 i.2.1 i.2.2 * κ⁻¹) := by
    constructor
    · intro hb i hi
      rw [← hl i.1 (mem_loopsOver.1 hi)]
      exact hb _ _ _
    · intro hb x Γ Γ'
      by_cases hx : x ∈ s
      · rw [hl x hx]
        exact hb ⟨x, Γ, Γ'⟩ (mem_loopsOver.2 hx)
      · rw [h1 x hx, InBall, Units.val_one, sub_self, norm_zero]
        exact hr.pos.le
  rw [e, hβ₂] at hD ⊢
  refine H (loopsOver s) (fun i ↦ realWt P P' i.1) _ κ
    ⟨fun i _ ↦ realWt_nonneg i.1, by rw [sum_realWt, hs], fun i _ ↦ hG _ _ _, hκ, hc₀.le, hcr,
      fun i _ ↦ hc _ _ _⟩ M (fun hb ↦ ?_) (fun hb ↦ ?_) hD
  · rw [hMdef, avg, ite_eq_left (hball.2 hb), hβ]; group
  · rw [hMdef, avg, ite_eq_right (mt hball.1 hb)]; group

end Average

/-! ### The loops of a bond and its central bond -/

namespace Config

open LatticePaths BlockPaths AxialReference RelativeAverage RetainedUnit AverageHolo Average

variable {n h : ℕ} [NeZero n] {y : Site n} {μ : Fin 4} {V V' : Config N n}

/-- **Two configurations agree off the central bond of `c`**: they are equal on the positive bonds
with both ends in the two blocks of the bond `c = (y, y + L e_μ)`, `L = 2h + 1`, other than the
central bond `b_0` (the hypothesis of `lem:central-bond`). -/
def EqOffBZero (h : ℕ) (y : Site n) (μ : Fin 4) (V V' : Config N n) : Prop :=
  ∀ σ z, (Bm y h z ∨ Bp y h μ z) → (Bm y h (z + unit n σ) ∨ Bp y h μ (z + unit n σ)) →
    (σ, z) ≠ bZero y μ h → V σ z = V' σ z

omit [NeZero n] in
theorem EqOffBZero.symm (h' : EqOffBZero h y μ V V') : EqOffBZero h y μ V' V :=
  fun σ z hz hz' hne ↦ (h' σ z hz hz' hne).symm

/-- A staircase path along a multiple of a basis vector is a straight segment. -/
theorem stair_single (y : Site n) (μ : Fin 4) (a : ℤ) : ∀ {l : List (Fin 4)} (o : Fin 4 → ℤ),
    l.Nodup → μ ∈ l → stair y (Pi.single μ a) l o = segZ μ (ofs y o) a
  | σ :: l, o, hl, hμ => by
    rw [stair_cons]
    by_cases hσ : σ = μ
    · subst hσ
      have hne : ∀ τ ∈ l, τ ≠ σ := fun τ hτ e ↦ (List.nodup_cons.1 hl).1 (e ▸ hτ)
      rw [stair_zero_coords y _ l _ fun τ hτ ↦ Pi.single_eq_of_ne (hne τ hτ) _, List.append_nil,
        Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hσ, segZ_zero, List.nil_append, Pi.single_zero, add_zero]
      exact stair_single y μ a o (List.nodup_cons.1 hl).2
        ((List.mem_cons.1 hμ).resolve_left (Ne.symm hσ))

/-- **The loops on the line are trivial**: for a point `x` of the block on the line through `c_-` in
the direction of `c`, all four parts of the loop `ℓ_c(x, Γ, Γ')` run on this line, and its holonomy
is `1` for every configuration. -/
theorem hol_lpathZ_eq_one_of_line (V : Config N n) (y : Site n) (μ : Fin 4) (L : ℤ) {x : Pts h}
    (hx : ∀ σ, σ ≠ μ → offP h x σ = 0) (Γ Γ' : Ords (offP h x)) :
    V.hol (lpathZ y μ L (offP h) (ordG h) x Γ Γ') = 1 := by
  have e : offP h x = Pi.single μ (offP h x μ) := by
    funext σ
    by_cases hσ : σ = μ
    · subst hσ; rw [Pi.single_eq_same]
    · rw [hx σ hσ, Pi.single_eq_of_ne hσ]
  have hs : ∀ (z : Site n) (Γ : Ords (offP h x)),
      stair z (offP h x) (ordG h x Γ) 0 = segZ μ z (offP h x μ) := fun z Γ ↦ by
    have hp := ordG_perm h x Γ
    rw [show stair z (offP h x) (ordG h x Γ) 0 =
      stair z (Pi.single μ (offP h x μ)) (ordG h x Γ) 0 by rw [← e],
      stair_single z μ _ 0 (hp.nodup_iff.2 (by decide)) (hp.mem_iff.2 (by fin_cases μ <;> simp)),
      ofs_zero]
  rw [hol_lpathZ, hs, hs, show ofs y (offP h x) = ofs y (Pi.single μ (offP h x μ)) by rw [← e],
    ofs_single, ofs_single, ← hol_segZ_add, mul_inv_eq_one, mul_inv_eq_iff_eq_mul,
    ← hol_segZ_add, add_comm]

variable (hn : 4 * h + 2 ≤ n) (hV : EqOffBZero h y μ V V')
include hn hV

/-- The two configurations agree on the bonds of the first block. -/
theorem EqOffBZero.val_eq_of_bm (t : Bond n) (h₁ : Bm y h t.site) (h₂ : Bm y h t.plus) :
    V.val t = V'.val t :=
  val_eq_of_pos (fun σ z hz hz' ↦ hV σ z (Or.inl hz) (Or.inl hz') fun e ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact zc_add_unit_not_Bm hn y _ hz') t h₁ h₂

/-- The two configurations agree on the bonds of the second block. -/
theorem EqOffBZero.val_eq_of_bp (t : Bond n) (h₁ : Bp y h μ t.site) (h₂ : Bp y h μ t.plus) :
    V.val t = V'.val t :=
  val_eq_of_pos (fun σ z hz hz' ↦ hV σ z (Or.inr hz) (Or.inr hz') fun e ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact disj (zc_Bm hn y _) hz) t h₁ h₂

/-- The transports of the two configurations from `c_-` along staircase paths of the block agree. -/
theorem EqOffBZero.hol_stair {m : Fin 4 → ℤ} (hm : InM h m) {l : List (Fin 4)} (hl : l.Nodup) :
    V.hol (stair y m l 0) = V'.hol (stair y m l 0) :=
  StraightExtension.hol_congr_of _ fun t ht ↦ hV.val_eq_of_bm hn t
    (stair_in_block hn hm l hl t ht).1 (stair_in_block hn hm l hl t ht).2

/-- The transports of the two configurations from `c_+` along staircase paths of the block agree. -/
theorem EqOffBZero.hol_stair_cPlus {m : Fin 4 → ℤ} (hm : InM h m) {l : List (Fin 4)}
    (hl : l.Nodup) : V.hol (stair (cPlus y μ h) m l 0) = V'.hol (stair (cPlus y μ h) m l 0) :=
  StraightExtension.hol_congr_of _ fun t ht ↦ hV.val_eq_of_bp hn t
    (bp_of_bm_plus hn (stair_in_block hn hm l hl t ht).1)
    (bp_of_bm_plus hn (stair_in_block hn hm l hl t ht).2)

/-- **The straight path of a point off the line does not contain `b_0`**: the transports of the two
configurations along `[x, x + c]` agree if `x` is not on the line through `c_-` in the direction of
`c`. -/
theorem EqOffBZero.hol_segZ_of_not_line {x : Pts h} (hx : ¬ ∀ σ, σ ≠ μ → offP h x σ = 0) :
    V.hol (segZ μ (ofs y (offP h x)) ((2 * h + 1 : ℕ) : ℤ)) =
      V'.hol (segZ μ (ofs y (offP h x)) ((2 * h + 1 : ℕ) : ℤ)) := by
  push Not at hx
  obtain ⟨σ, hσ, hσ0⟩ := hx
  -- the coordinates `σ ≠ μ` of the sites of the path are those of `x`
  have key : ∀ i ≤ 2 * h + 1, ofs y (offP h x) + i • dvec μ true ≠ zc y μ h := fun i hi e ↦ hσ0 ?_
  · refine StraightExtension.hol_congr_of _ fun t ht ↦ ?_
    have hb := (StraightExtension.paths_in hn μ (offP_inM h x) [] List.nodup_nil).2.2 t ht
    rw [RegularAverages.segZ_nat] at ht
    obtain ⟨i, hi, hs, hp⟩ := mem_seg_iff ht
    exact val_eq_of_pos (S := fun z ↦ (Bm y h z ∨ Bp y h μ z) ∧ z ≠ zc y μ h)
      (fun τ z hz hz' ↦ hV τ z hz.1 hz'.1 fun e ↦ hz.2 (congrArg Prod.snd e)) t
      ⟨hb.1, hs ▸ key i hi.le⟩ ⟨hb.2, hp ▸ key (i + 1) hi⟩
  have e₁ : ofs y (offP h x + Pi.single μ (i : ℤ)) = ofs y (Pi.single μ (h : ℤ)) := by
    rw [ofs_add_single]; exact (congrArg _ (nsmul_dvec μ true i)).symm.trans e
  have hlt : ∀ τ, |(offP h x + Pi.single μ (i : ℤ) : Fin 4 → ℤ) τ -
      (Pi.single μ (h : ℤ) : Fin 4 → ℤ) τ| < n := fun τ ↦ by
    have := offP_inM h x τ
    rw [abs_lt]
    by_cases hτ : τ = μ
    · subst hτ
      simp only [Pi.add_apply, Pi.single_eq_same]
      constructor <;> omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hτ]
      constructor <;> omega
  simpa [Pi.single_eq_of_ne hσ] using congrFun (AxialRegular.ofs_inj_lt y e₁ hlt) σ

/-- **`U([c]) = k Ũ([c])`** (Core, the proof of `lem:central-bond`): for two configurations which
agree off the central bond `b_0`, where `k` is the conjugate of `U(b_0) Ũ(b_0)⁻¹` by the transport
from `c_-` to `b_0`. -/
theorem EqOffBZero.hol_segZ :
    V.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) =
      V'.hol (segZ μ y h) * (V μ (zc y μ h) * (V' μ (zc y μ h))⁻¹) * (V'.hol (segZ μ y h))⁻¹ *
        V'.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) := by
  -- the path `[c]` is the path to `b_0`, the bond `b_0`, and the path from it to `c_+`
  have key : ∀ W : Config N n, W.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) =
      W.hol (segZ μ y h) * W μ (zc y μ h) * (W.hol (segZ μ (cPlus y μ h) (-h)))⁻¹ := fun W ↦ by
    have h₁ := hol_segZ_succ (U := W) μ y (h : ℤ)
    have h₂ := hol_segZ_add (U := W) μ y ((2 * h + 1 : ℕ) : ℤ) (-h)
    rw [show ((2 * h + 1 : ℕ) : ℤ) + -h = h + 1 by push_cast; ring, h₁, ← ofs_single, ← ofs_single]
      at h₂
    rw [eq_mul_inv_iff_mul_eq]
    exact h₂.symm
  have hin : ∀ a : ℤ, |a| ≤ h → InM h (Pi.single μ a) := fun a ha σ ↦ by
    rw [abs_le] at ha
    by_cases hσ : σ = μ
    · subst hσ; rw [Pi.single_eq_same]; exact ha
    · rw [Pi.single_eq_of_ne hσ]; omega
  have hseg : ∀ (z : Site n) (a : ℤ), segZ μ z a = stair z (Pi.single μ a) [μ] 0 := fun z a ↦ by
    rw [stair_single z μ a 0 (List.nodup_singleton μ) (List.mem_singleton_self μ), ofs_zero]
  have hP : V.hol (segZ μ y h) = V'.hol (segZ μ y h) := by
    rw [hseg]; exact hV.hol_stair hn (hin _ (by simp)) (List.nodup_singleton μ)
  have hQ : V.hol (segZ μ (cPlus y μ h) (-h)) = V'.hol (segZ μ (cPlus y μ h) (-h)) := by
    rw [hseg]; exact hV.hol_stair_cPlus hn (hin _ (by simp)) (List.nodup_singleton μ)
  rw [key V, key V', hP, hQ]
  group

/-- **`U(ℓ) = Ũ(ℓ) k⁻¹` for the loops off the line** (Core, the proof of `lem:central-bond`): the
loop `ℓ_c(x, Γ, Γ')` of a point `x` off the line through `c_-` in the direction of `c` contains
`b_0` in its last part `[c]⁻¹` only. -/
theorem EqOffBZero.hol_lpathZ {κ : GLN}
    (hκ : V.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) = κ * V'.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)))
    {x : Pts h} (hx : ¬ ∀ σ, σ ≠ μ → offP h x σ = 0) (Γ Γ' : Ords (offP h x)) :
    V.hol (lpathZ y μ ((2 * h + 1 : ℕ) : ℤ) (offP h) (ordG h) x Γ Γ') =
      V'.hol (lpathZ y μ ((2 * h + 1 : ℕ) : ℤ) (offP h) (ordG h) x Γ Γ') * κ⁻¹ := by
  have hnd : ∀ Γ, (ordG h x Γ).Nodup := fun Γ ↦ (ordG_perm h x Γ).nodup_iff.2 (by decide)
  have h₂ := hV.hol_stair_cPlus hn (offP_inM h x) (hnd Γ')
  rw [cPlus] at h₂
  rw [AverageHolo.hol_lpathZ, AverageHolo.hol_lpathZ, hV.hol_stair hn (offP_inM h x) (hnd Γ), h₂,
    hV.hol_segZ_of_not_line hn hx, hκ]
  group

omit hn hV

/-- **The central bond, for configurations** (Core, `lem:central-bond`): for `L = 2h + 1` there is a
number `c > 0`, which depends on `h`, `G` and `r_G` only, with the following property.  Let `V`,
`V'` be configurations with values in `G` which agree on the bonds of the two blocks of the bond
`c = (y, y + L e_μ)` other than its central bond `b_0`.  If the loops of `c` for `V'` are within `c`
of `1`, and `D = M(V)(c) M(V')(c)⁻¹` for upstream's average `AverageHolo.avgG` has `‖D - 1‖ ≤ c`,
then `‖V(b_0) V'(b_0)⁻¹ - 1‖ ≤ π L³ ‖D - 1‖`. -/
theorem exists_norm_bZero_sub_one_le {G : GaugeGroup N} {r : ℝ} (hr : G.IsLogRadius r) (h : ℕ) :
    ∃ c > 0, ∀ {n : ℕ} [NeZero n], 4 * h + 2 ≤ n → ∀ (y : Site n) (μ : Fin 4) (V V' : Config N n),
      LatticeKappa.IsGField G V → LatticeKappa.IsGField G V' → EqOffBZero h y μ V V' →
      (∀ x Γ Γ', InBall c
        (V'.hol (lpathZ y μ ((2 * h + 1 : ℕ) : ℤ) (offP h) (ordG h) x Γ Γ'))) →
      ‖((avgG (InBall r) logU V y μ h ((2 * h + 1 : ℕ) : ℤ) *
        (avgG (InBall r) logU V' y μ h ((2 * h + 1 : ℕ) : ℤ))⁻¹ : GLN) : Mat) - 1‖ ≤ c →
      ‖((V μ (zc y μ h) * (V' μ (zc y μ h))⁻¹ : GLN) : Mat) - 1‖ ≤
        Real.pi * ((2 * h + 1 : ℕ) : ℝ) ^ 3 *
          ‖((avgG (InBall r) logU V y μ h ((2 * h + 1 : ℕ) : ℤ) *
            (avgG (InBall r) logU V' y μ h ((2 * h + 1 : ℕ) : ℤ))⁻¹ : GLN) : Mat) - 1‖ := by
  set q : ℝ := (((2 * h + 1 : ℕ) : ℝ) ^ 3)⁻¹ with hq
  obtain ⟨c, hc₀, -, H⟩ := exists_norm_sub_one_le_of_avg hr (q := q) (by positivity)
  refine ⟨c, hc₀, fun {n} _ hn y μ V V' hGV hGV' hV hl hD ↦ ?_⟩
  -- the conjugate `κ = P b P⁻¹` of `b = V(b_0) V'(b_0)⁻¹`
  have hmem' : ∀ γ, V'.hol γ ∈ G.carrier := hGV'.hol_mem
  set P := V'.hol (segZ μ y h)
  set b : GLN := V μ (zc y μ h) * (V' μ (zc y μ h))⁻¹ with hbdef
  have hκ : V.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) =
      P * b * P⁻¹ * V'.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) := hV.hol_segZ hn
  have hκG : P * b * P⁻¹ ∈ G.carrier :=
    G.carrier.mul_mem (G.carrier.mul_mem (hmem' _)
      (G.carrier.mul_mem (hGV μ _) (G.carrier.inv_mem (hGV' μ _)))) (G.carrier.inv_mem (hmem' _))
  -- the points of the block off the line
  set s : Finset (Pts h) := (Finset.univ.filter fun x ↦ ∀ σ, σ ≠ μ → offP h x σ = 0)ᶜ with hs
  have hmem : ∀ x, x ∈ s ↔ ¬ ∀ σ, σ ≠ μ → offP h x σ = 0 := fun x ↦ by simp [hs]
  have hcard : (s.card : ℝ) / Fintype.card (Pts h) = 1 - q := by
    rw [hs, Finset.card_compl, card_line, Nat.cast_sub, card_pts, hq]
    · push_cast
      field_simp
    · rw [card_pts]; exact Nat.le_self_pow (by norm_num) _
  have : ∀ x : Pts h, Nonempty (Ords (offP h x)) := fun x ↦
    Fintype.card_pos_iff.1 (card_ords_pos _)
  rw [← norm_conj_sub_one' (G.unitary _ (hmem' _) : IsU P),
    show Real.pi * ((2 * h + 1 : ℕ) : ℝ) ^ 3 = Real.pi / q by rw [hq, div_inv_eq_mul]]
  simp only [avgG, avgZ, hκ] at hD ⊢
  refine H s _ _ _ _ _ _ _ _ hcard hκG ?_ ?_ ?_ ?_ ?_ hD
  · exact fun x Γ Γ' ↦ by rw [loop_eq_holZ]; exact hmem' _
  · exact fun x Γ Γ' ↦ by rw [loop_eq_holZ]; exact hl x Γ Γ'
  · intro x hx Γ Γ'
    rw [← hκ, loop_eq_holZ, loop_eq_holZ]
    exact hV.hol_lpathZ hn hκ ((hmem x).1 hx) Γ Γ'
  · intro x hx Γ Γ'
    rw [← hκ, loop_eq_holZ]
    exact hol_lpathZ_eq_one_of_line _ _ _ _ (not_not.1 (mt (hmem x).2 hx)) Γ Γ'
  · intro x hx Γ Γ'
    rw [loop_eq_holZ]
    exact hol_lpathZ_eq_one_of_line _ _ _ _ (not_not.1 (mt (hmem x).2 hx)) Γ Γ'

end Config

namespace WilsonLoop

open CoreLean.Average

variable {G : GaugeGroup N} {L : ℕ}

/-- **Two gauge fields which are equal on the bonds of the two blocks of `c` other than the central
bond agree off the central bond of `c`** in the sense of `Config.EqOffBZero`. -/
theorem _root_.CoreLean.Config.EqOffBZero.of_blockPair {n : ℕ} [NeZero (L * n)]
    {c : Fin 4 × Site n} {U U' : GField G (L * n)}
    (h : ∀ b ∈ Form1.bondsIn (blockPair L c.1 c.2), b ≠ unitCentralBond L c →
      U b.1 b.2 = U' b.1 b.2) :
    Config.EqOffBZero (L / 2) (scaleSite L c.2) c.1 U.toConfig U'.toConfig :=
  fun σ z hz hz' hne ↦
    congrArg Subtype.val (h (σ, z) ⟨hz, hz'⟩ (by rwa [unitCentralBond_eq_bZero]))

/-- **The central bond** (Core, `lem:central-bond`): for odd `L` there is a number
`c₉ ∈ (0, 1/(4 L⁴)]`, which depends on `L`, `G` and `r_G` only, with the following property.  Let
`c` be a positive bond of the coarse lattice, `b_0` its central bond (`unitCentralBond`), and `U`,
`Ũ` gauge fields which are equal on the bonds with both ends in the two blocks of `c` other than
`b_0`. If `‖Ũ(ℓ) - 1‖ ≤ c₉` for every loop `ℓ` of `c`, and `ϱ = ‖M(U)(c) M(Ũ)(c)⁻¹ - 1‖ ≤ c₉`, then
`‖U(b_0) Ũ(b_0)⁻¹ - 1‖ ≤ π L³ ϱ`.

The Core's bound is `π L⁴ ϱ`; see the implementation notes for the power of `L`.  The bond `c` is
positive; the statement for the opposite bond follows, as the average and the field at an opposite
bond are the inverses. -/
theorem exists_norm_unitCentralBond_sub_one_le [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hL : Odd L) :
    ∃ c₉ > 0, c₉ ≤ 1 / (4 * (L : ℝ) ^ 4) ∧ ∀ {n : ℕ} [NeZero (L * n)], 2 ≤ n →
      ∀ (c : Fin 4 × Site n) (U U' : GField G (L * n)),
        (∀ b ∈ Form1.bondsIn (blockPair L c.1 c.2), b ≠ unitCentralBond L c →
          U b.1 b.2 = U' b.1 b.2) →
        U'.toConfig.AvgLoopsAt c₉ L c.1 c.2 →
        ‖(((blockAverage G hr L U c.1 c.2 * (blockAverage G hr L U' c.1 c.2)⁻¹ : G.carrier) :
          GLN) : Mat) - 1‖ ≤ c₉ →
        ‖(((U (unitCentralBond L c).1 (unitCentralBond L c).2 *
            (U' (unitCentralBond L c).1 (unitCentralBond L c).2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤
          Real.pi * (L : ℝ) ^ 3 *
            ‖(((blockAverage G hr L U c.1 c.2 * (blockAverage G hr L U' c.1 c.2)⁻¹ : G.carrier) :
              GLN) : Mat) - 1‖ := by
  have hL₂ : 2 * (L / 2) + 1 = L := Nat.two_mul_div_two_add_one_of_odd hL
  have hL₀ := hL.pos
  obtain ⟨c, hc₀, H⟩ := Config.exists_norm_bZero_sub_one_le hr (L / 2)
  rw [hL₂] at H
  refine ⟨min c (1 / (4 * (L : ℝ) ^ 4)), lt_min hc₀ (by positivity), min_le_right _ _,
    fun {n} _ hn b U U' hU hl hD ↦ ?_⟩
  have h := H (by nlinarith) (scaleSite L b.2) b.1 U.toConfig U'.toConfig U.isGField_toConfig
    U'.isGField_toConfig (.of_blockPair hU) (fun x Γ Γ' ↦ (hl x Γ Γ').trans (min_le_left _ _))
    (hD.trans (min_le_left _ _))
  rw [unitCentralBond_eq_bZero]
  exact h

end WilsonLoop

end CoreLean
