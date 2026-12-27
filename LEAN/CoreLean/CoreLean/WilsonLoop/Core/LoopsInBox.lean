module

public import CoreLean.RelativeAverageLevels
public import CoreLean.WilsonLoop.Core.BondLoops
public import CoreLean.WilsonLoop.Lattice.ConfigHol
public import CoreLean.WilsonLoop.Proof.BlockAverage

/-!
# The loops of a bond read the box only, and lie in a ball near a small field

The average of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`) at a bond
`c = (y, y + L e_μ)`, `L = 2h + 1`, takes its first branch where the loops `ℓ_c(x, Γ, Γ')` of the
bond lie in the ball `‖W - 1‖ ≤ r_G` (`RelativeAverage.LoopsIn (Average.InBall r_G)`).  The loops
are paths in the two blocks `B(c₋) ∪ B(c₊)` of the bond, of at most `6L` bonds.  This file states
the two consequences which put the loops of a field near the trivial one in the ball:

* the condition reads the field only on the bonds of the two blocks (`LoopsIn.congr`);
* if the field is, in a gauge which is trivial at `c₋`, of the form `e^{iX}` on the bonds of the
  two blocks with `‖X‖ ≤ a`, its loops lie in the ball of radius `e^{6La} - 1`
  (`loopsIn_inBall_of_gauge_eq_expU`); in particular the loops of `e^{iA'}U` for a gauge field `U`
  with plaquettes at most `α₀` on the box of the bond and `‖A'‖ ≤ α₁` on its bonds lie in the
  ball of radius `e^{6LK(α₀ + α₁)} - 1`, `K = redK N h` (`loopsIn_inBall_moveC`), through upstream's
  reduction of the box to the axial gauge (`RelativeAverage.reduce_box_supp`).

The last statement is the quantitative form of the condition `LoopsGood` (the unit ball) of
upstream's `RelativeAverage.core_good`: the Core's average needs the ball of radius `r_G < 1`.

## Main statements

* `CoreLean.RelativeAverage.mem_box_of_mem_lpath`: the bonds of a loop of `c` lie in
  `B(c₋) ∪ B(c₊)`.
* `CoreLean.RelativeAverage.LoopsIn.congr`, `CoreLean.RelativeAverage.LoopsIn.congr_iff`:
  `LoopsIn` reads the field on these bonds only.
* `CoreLean.RelativeAverage.loopsIn_inBall_of_gauge_eq_expU`,
  `CoreLean.RelativeAverage.loopsIn_inBall_moveC`: the loops of a field near the trivial one lie
  in a ball; `CoreLean.RelativeAverage.loopsIn_inBall_of_eq_expU_mul`: the same for a field which
  is a small move of a gauge field on the two blocks only.

## References

* Core, `def:average`, `def:block-paths`, `lem:average-domain`, `lem:block-holonomies`,
  `prop:relative-average`.
-/

@[expose] public section

open Matrix NormedSpace

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RelativeAverage

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo AxialReference
  StraightExtension

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {h : ℕ} {y : Site n} {μ : Fin 4}

/-- **The loops of a bond lie in its two blocks** (Core, `def:block-paths`): every bond of a loop
`ℓ_c(x, Γ, Γ')` of the bond `c` from `y` in the direction `μ` has both ends in
`B(c₋) ∪ B(c₊)`, on a lattice with at least `4h + 2` points per side. -/
theorem mem_box_of_mem_lpath (hn : 4 * h + 2 ≤ n) {x : Pts h} {Γ Γ' : Ords (offP h x)}
    {t : Bond n} (ht : t ∈ lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1)
      (offP h) (ordG h) x Γ Γ') :
    (Bm y h t.site ∨ Bp y h μ t.site) ∧ (Bm y h t.plus ∨ Bp y h μ t.plus) := by
  have hrv : ∀ γ : List (Bond n), (∀ t ∈ γ, (Bm y h t.site ∨ Bp y h μ t.site) ∧
      (Bm y h t.plus ∨ Bp y h μ t.plus)) → ∀ t ∈ rv γ, (Bm y h t.site ∨ Bp y h μ t.site) ∧
      (Bm y h t.plus ∨ Bp y h μ t.plus) := fun γ hγ t ht => by
    have := hγ _ (mem_rv_iff.1 ht)
    rw [Bond.rev_site, Bond.rev_plus] at this
    exact ⟨this.2, this.1⟩
  have hseg : ∀ t ∈ segZ μ y ((2 * h + 1 : ℕ) : ℤ), (Bm y h t.site ∨ Bp y h μ t.site) ∧
      (Bm y h t.plus ∨ Bp y h μ t.plus) := by
    have := (paths_in (y := y) hn μ (inM_zero h) [] List.nodup_nil).2.2
    rwa [ofs_zero] at this
  have hnd : ∀ Γ : Ords (offP h x), (ordG h x Γ).Nodup := fun Γ =>
    (ordG_perm h x Γ).nodup_iff.2 (by decide)
  simp only [lpath, List.mem_append] at ht
  rcases ht with ((ht | ht) | ht) | ht
  · exact (paths_in hn μ (offP_inM h x) _ (hnd Γ)).1 t ht
  · exact (paths_in hn μ (offP_inM h x) [] List.nodup_nil).2.2 t ht
  · exact hrv _ (paths_in hn μ (offP_inM h x) _ (hnd Γ')).2.1 t ht
  · exact hrv _ hseg t ht

variable {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}

/-- **The loops of a bond read the field on its two blocks only** (Core, `def:average`,
`lem:average`(ii)): two fields which agree on the bonds of `B(c₋) ∪ B(c₊)` have their loops in a
set together.  Upstream's `RelativeAverage.loopsGood_local` is the case of the open unit ball. -/
theorem LoopsIn.congr (hn : 4 * h + 2 ≤ n) {V V' : Config N n}
    (hVV : ∀ ν z, (Bm y h z ∨ Bp y h μ z) → (Bm y h (z + unit n ν) ∨ Bp y h μ (z + unit n ν)) →
      V ν z = V' ν z) (hV : LoopsIn inN V y μ h) : LoopsIn inN V' y μ h := by
  have hval := val_eq_of_pos (S := fun z => Bm y h z ∨ Bp y h μ z) hVV
  intro x Γ Γ'
  rw [← hol_congr_of _ fun t ht ↦ hval t (mem_box_of_mem_lpath hn ht).1
    (mem_box_of_mem_lpath hn ht).2]
  exact hV x Γ Γ'

/-- **Two fields which agree on the two blocks of a bond have their loops in a set together**
(`LoopsIn.congr` both ways). -/
theorem LoopsIn.congr_iff (hn : 4 * h + 2 ≤ n) {V V' : Config N n}
    (hVV : ∀ ν z, (Bm y h z ∨ Bp y h μ z) → (Bm y h (z + unit n ν) ∨ Bp y h μ (z + unit n ν)) →
      V ν z = V' ν z) : LoopsIn inN V y μ h ↔ LoopsIn inN V' y μ h :=
  ⟨LoopsIn.congr hn hVV, LoopsIn.congr hn fun ν z hz hz' ↦ (hVV ν z hz hz').symm⟩

/-- **The loops of a field which is `e^{iX}` in a gauge trivial at `c₋`** (Core, the proof of
`lem:average-domain`): if `u(y) = 1` and `V^u = e^{iX}` on the bonds of the two blocks
`B(c₋) ∪ B(c₊)` of the bond `c` from `y` in the direction `μ`, with `‖X‖ ≤ a` there, then every
loop of `c` lies in the ball of radius `e^{6La} - 1`, `L = 2h + 1`: a loop has at most `6L`
bonds (`AverageHolo.length_lpath`), and its holonomies at `V` and `V^u` agree since it is closed
at `y`. -/
theorem loopsIn_inBall_of_gauge_eq_expU (hn : 4 * h + 2 ≤ n) {V : Config N n}
    {u : Site n → GLN} (hu : u y = 1) {X : Fin 4 → Site n → Mat} {a : ℝ} (ha : 0 ≤ a)
    (hX : ∀ ν z, (Bm y h z ∨ Bp y h μ z) → (Bm y h (z + unit n ν) ∨ Bp y h μ (z + unit n ν)) →
      V.gauge u ν z = expU (Complex.I • X ν z) ∧ ‖X ν z‖ ≤ a) :
    LoopsIn (Average.InBall (Real.exp (6 * (2 * h + 1) * a) - 1)) V y μ h := by
  intro x Γ Γ'
  have hg := hol_lpath_gauge V u y μ h x Γ Γ'
  rw [hu, one_mul, _root_.inv_one, mul_one] at hg
  change ‖((V.hol _ : GLN) : Mat) - 1‖ ≤ _
  rw [← hg]
  have hb : ∀ σ w, (Bm y h w ∨ Bp y h μ w) → (Bm y h (w + unit n σ) ∨ Bp y h μ (w + unit n σ)) →
      ‖((V.gauge u σ w : GLN) : Mat) - 1‖ ≤ Real.exp a - 1 ∧
        ‖(((V.gauge u σ w)⁻¹ : GLN) : Mat) - 1‖ ≤ Real.exp a - 1 := fun σ w hw hw' ↦ by
    obtain ⟨he, hle⟩ := hX σ w hw hw'
    have hexp : ∀ Y : Mat, ‖Y‖ ≤ a → ‖NormedSpace.exp Y - 1‖ ≤ Real.exp a - 1 := fun Y hY ↦
      (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ Y).trans
        (sub_le_sub_right (Real.exp_le_exp.2 hY) 1)
    have hY : ‖Complex.I • X σ w‖ ≤ a := by rwa [norm_smul, Complex.norm_I, one_mul]
    rw [he, expU_inv, expU_val, expU_val]
    exact ⟨hexp _ hY, hexp _ (by rwa [norm_neg])⟩
  refine (Config.norm_hol_sub_one_le_exp hb fun t ht ↦ mem_box_of_mem_lpath hn ht).trans
    (sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ ha)) 1)
  exact_mod_cast length_lpath y μ (offP h) (ordG h) (offP_inM h) (ordG_perm h) x Γ Γ'

/-- **The loops of `e^{iA'}U` near a gauge field with small plaquettes lie in a ball** (Core,
`lem:average-domain`(ii), `prop:relative-average`; the quantitative form of the condition
`LoopsGood` of upstream's `RelativeAverage.core_good`): let `U` be a gauge field whose plaquettes
in the box of the bond `c` from `y` in the direction `μ` are at most `α₀`, and `A'` a form with
`‖A'‖ ≤ α₁` on the bonds of the two blocks of `c`, with `α₀, α₁ ≤ 1/(8K)`, `K = redK N h`.  Then
the loops of `c` of `e^{iA'}U` lie in the ball of radius `e^{6LK(α₀ + α₁)} - 1`, `L = 2h + 1`:
in the axial gauge `u` of the box, trivial at `y` (`uG_base`), `(e^{iA'}U)^u = e^{iX}` on the
bonds of the two blocks with `‖X‖ ≤ K(α₀ + α₁)` (`reduce_box_supp`). -/
theorem loopsIn_inBall_moveC {U : Config N n} (hU : U.IsGaugeField) (hn : 4 * h + 4 ≤ n)
    {α₀ α₁ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₀c : α₀ ≤ 1 / (8 * redK N h))
    (hα₁c : α₁ ≤ 1 / (8 * redK N h))
    (hplq : ∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
      hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀)
    {A' : Fin 4 → Site n → Mat} (hA' : ∀ ρ z, BoxBond y h μ ρ z → ‖A' ρ z‖ ≤ α₁) :
    LoopsIn (Average.InBall (Real.exp (6 * (2 * h + 1) * (redK N h * (α₀ + α₁))) - 1))
      (moveC U A') y μ h := by
  classical
  obtain ⟨X, -, hX, hag, -, -⟩ := reduce_box_supp hU hn y μ hα₀ hα₁ hα₀c hα₁c le_rfl hplq A' hA'
  refine loopsIn_inBall_of_gauge_eq_expU (X := X) (by omega) (uG_base U hn y)
    (by have := four_le_redK N h; positivity) fun ν z hz hz' ↦ ⟨?_, ?_⟩
  · rw [hag ν z ⟨hz, hz'⟩]
    simp [UX, moveC, oneC]
  · exact (norm_le_pi_norm (X ν) z).trans ((norm_le_pi_norm X ν).trans hX)

/-- **The loops of a small move of a gauge field on the two blocks of a bond lie in a ball** (Core,
`lem:average-domain`(ii)): `loopsIn_inBall_moveC` for a configuration `V` which is `e^{iA'}U` with
`‖A'‖ ≤ α₁` on the bonds of the two blocks of the bond only. -/
theorem loopsIn_inBall_of_eq_expU_mul {U V : Config N n} (hU : U.IsGaugeField)
    (hn : 4 * h + 4 ≤ n) {α₀ α₁ : ℝ} (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁)
    (hα₀c : α₀ ≤ 1 / (8 * redK N h)) (hα₁c : α₁ ≤ 1 / (8 * redK N h))
    (hplq : ∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
      hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀)
    (hV : ∀ ρ z, BoxBond y h μ ρ z → ∃ A' : Mat, ‖A'‖ ≤ α₁ ∧
      V ρ z = expU (Complex.I • A') * U ρ z) :
    LoopsIn (Average.InBall (Real.exp (6 * (2 * h + 1) * (redK N h * (α₀ + α₁))) - 1)) V y μ h := by
  choose! A' hA' hVA using hV
  exact LoopsIn.congr (by omega) (fun ν z hz hz' ↦ (hVA ν z ⟨hz, hz'⟩).symm)
    (loopsIn_inBall_moveC hU hn hα₀ hα₁ hα₀c hα₁c hplq hA')

end RelativeAverage

end CoreLean
