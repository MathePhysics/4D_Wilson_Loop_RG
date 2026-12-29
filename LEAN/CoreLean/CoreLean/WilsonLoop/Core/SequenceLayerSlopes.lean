module

public import CoreLean.RetainedAdmissibleTransformation
public import CoreLean.RetainedInteriorStraddling
public import CoreLean.WilsonLoop.Core.SequenceAverageGradientOne
public import CoreLean.WilsonLoop.Core.SequenceBlockMeanOne
public import CoreLean.WilsonLoop.Lattice.SitePeriodic

/-!
# Block averages with constant slopes along the layer bonds

For a sequence of domains `Ω_0 = 𝕋 ⊇ Ω_1 ⊇ ⋯ ⊇ Ω_k ⊇ Ω_{k+1} = ∅` (Core `def:sequence`) and a
logarithm with `log 1 = 0`, let `ψ_j = Q'_j(1)λ` be the block averages of a fine `0`-form `λ` at
the trivial configuration, on the lattices `T^{(j)}` of spacing `a_j = a₀L^j`.  If `ψ_j` has the
slope `a_j⁻¹(ψ_j(y + a_je_μ) - ψ_j(y)) = -c_μ` along every positive bond `(y, y + a_je_μ)` of a
layer `Γ_j` (`LayerSlopes`), then:

* `ψ_j` has the slope `-c` along every bond of `T^{(j)}` with both ends outside `Ω_{j+1}`
  (`LayerSlopes.Qpcomp_one_add_unit_sub`), by induction on `j`: such a bond with an end in
  `Ω_j` is a layer bond, and one with both ends outside `Ω_j` (so `j ≥ 1`) joins two blocks of
  `T^{(j-1)}` outside `Ω_j`, on whose lines of bonds `ψ_{j-1}` has the slope `-c`, and the block
  mean scales the slopes by `L` (`SequenceOperators.QpStep_one_add_unit_sub`);
* `c = 0` (`LayerSlopes.eq_zero`): at the top level `Ω_{k+1} = ∅`, and the slopes along a line
  around the torus `T^{(k)}` sum to zero;
* `ψ_j` is one constant `X` at the points of `T^{(j)}` outside `Ω_{j+1}`, for every `j ≤ k`
  (`LayerSlopes.exists_Qpcomp_one_eq`), by a downward induction: `ψ_k` has the slopes `0`
  everywhere, and a point of `T^{(j)}` outside `Ω_{j+1}` lies in the block of a point of
  `T^{(j+1)}` outside `Ω_{j+1}`, a block on which `ψ_j` has the slopes `0`, so that it equals its
  mean `ψ_{j+1} = X` there (`SequenceOperators.QpStep_one_eq_of_add_unit_eq`).

The geometry rests on the points `levelPoint S j x` of the torus of the sites `x` of `T^{(j)}`: a
block `B(y)` of `T^{(j)}` lies inside `Ω_{j+1}` or outside it, as its centre `y ∈ T^{(j+1)}` does
(`RetainedGauge.levelPoint_ofs_up_mem_Ω_succ_iff`).

## Main definitions

* `CoreLean.SequenceOperators.LayerSlopes`: the block averages of `λ` have the slope `-c` along
  the layer bonds.

## Main statements

* `CoreLean.SequenceOperators.LayerSlopes.Qpcomp_one_add_unit_sub`: the slope `-c` along the
  bonds outside `Ω_{j+1}`.
* `CoreLean.SequenceOperators.LayerSlopes.eq_zero`: `c = 0`.
* `CoreLean.SequenceOperators.LayerSlopes.exists_Qpcomp_one_eq`: the block averages are one
  constant outside `Ω_{j+1}`.
* `CoreLean.SequenceOperators.LayerSlopes.eq_zero_and_exists_Qpseq_eq_const`: `c = 0` and `Q'(1)λ`
  is constant on the determining set `𝐁`.
* `CoreLean.SequenceOperators.layerSlopes_iff_Qseq_eq_zero`: the hypothesis is
  `Q(1)(D_1λ + c) = 0`.

## References

* Core `def:sequence`, `eq:layers`, `def:operators`(i), `eq:block-average`.
* Supplement `S-prop:current-terms`(c): the definiteness of `Δ_𝖺(1)` used there; the argument
  along the layers is ours.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages LatticePaths BlockPaths
  AxialReference RetainedGauge RetainedInteriorParentChain

namespace Lattices.SeqDom

variable (S : SeqDom)

/-- The domain `Ω_{k+1}` above the top level is empty (`def:sequence`). -/
@[simp]
theorem Ω_k_add_one : S.Ω (S.k + 1) = ∅ :=
  S.Ω_top _ (Nat.lt_succ_self _)

end Lattices.SeqDom

namespace SequenceAverages

variable (S : SeqDom)

/-- The spacing `a_j = a₀L^j` of `T^{(j)}` does not vanish. -/
lemma ofReal_a0_mul_pow_ne_zero (j : ℕ) :
    ((a0 S : ℝ) : ℂ) * ((2 * hS S + 1 : ℕ) : ℂ) ^ j ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (a0_pos S).ne')
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega)))

end SequenceAverages

namespace RetainedGauge

variable (S : SeqDom) {j : ℕ}

/-- **A block of `T^{(j)}` lies in `Ω_{j+1}` or outside it, as its centre does**: for
`|d|_∞ ≤ h`, the point `Ly + d` of `T^{(j)}` lies in `Ω_{j+1}` iff `y ∈ T^{(j+1)}` does
(Core `def:sequence`: `Ω_{j+1}` is a union of cells of `T^{(j+1)}`), for `j < k`. -/
theorem levelPoint_ofs_up_mem_Ω_succ_iff (hj : j < S.k) (y : Site (nn (hS S) S.mT S.k (j + 1)))
    {d : Fin 4 → ℤ} (hd : InM (hS S) d) :
    levelPoint S j (ofs (up (hS S) S.mT S.k j y) d) ∈ S.Ω (j + 1) ↔
      levelPoint S (j + 1) y ∈ S.Ω (j + 1) := by
  rw [← parent_mem_Ω_iff S hj, parent_of_child S hj y d hd]

/-- **The lines between two blocks outside `Ω_{j+1}` lie outside `Ω_{j+1}`**: if `y` and
`y + e_μ` of `T^{(j+1)}` lie outside `Ω_{j+1}`, then so do the points `Ly + d + ie_μ`,
`|d|_∞ ≤ h`, `i ≤ L`, of `T^{(j)}` (`MultiscaleAverages.exists_inM_ofs_up_add_single`), for
`j < k`. -/
theorem levelPoint_ofs_up_add_single_notMem_Ω_succ (hj : j < S.k)
    {y : Site (nn (hS S) S.mT S.k (j + 1))} {μ : Fin 4}
    (hy : levelPoint S (j + 1) y ∉ S.Ω (j + 1))
    (hy' : levelPoint S (j + 1) (y + unit _ μ) ∉ S.Ω (j + 1))
    {d : Fin 4 → ℤ} (hd : InM (hS S) d) {i : ℕ} (hi : i ≤ 2 * hS S + 1) :
    levelPoint S j (ofs (up (hS S) S.mT S.k j y) (d + Pi.single μ (i : ℤ))) ∉ S.Ω (j + 1) := by
  obtain ⟨d', hd', e | e⟩ := exists_inM_ofs_up_add_single hj y μ hd hi <;> rw [e]
  · rwa [levelPoint_ofs_up_mem_Ω_succ_iff S hj y hd']
  · rwa [levelPoint_ofs_up_mem_Ω_succ_iff S hj _ hd']

/-- **A bond of `T^{(j)}` outside `Ω_{j+1}` with an end in `Ω_j` is a bond of the layer `Γ_j`**
(Core `eq:layers`), for `j ≤ k`. -/
theorem isLayerBond_levelPoint (hj : j ≤ S.k) {x : Site (nn (hS S) S.mT S.k j)} {μ : Fin 4}
    (hx : levelPoint S j x ∉ S.Ω (j + 1)) (hx' : levelPoint S j (x + unit _ μ) ∉ S.Ω (j + 1))
    (hin : levelPoint S j x ∈ S.Ω j ∨ levelPoint S j (x + unit _ μ) ∈ S.Ω j) :
    IsLayerBond S (j, levelPoint S j x, μ) := by
  rw [RetainedInteriorStraddling.levelPoint_step S hj x μ] at hin hx'
  exact ⟨hj, levelPoint_mem_lattice S hj x, hin, hx, hx'⟩

end RetainedGauge

namespace SequenceOperators

variable (S : SeqDom) {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-- **The block averages of `λ` at the trivial configuration have the slope `-c` along the layer
bonds**: `a_j⁻¹(ψ_j(y + a_je_μ) - ψ_j(y)) + c_μ = 0` for every positive bond `(y, y + a_je_μ)` of a
layer `Γ_j` (Core `eq:layers`), with `ψ_j = Q'_j(1)λ` (Core `def:operators`(i)) and the spacing
`a_j = a₀L^j`.  This is `Q(1)(D_1λ + c) = 0` (`MultiscaleAverages.Qcomp_one_D0L_add_const`). -/
def LayerSlopes (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (l : Form0 N (SequenceAverages.N0 S)) (c : Fin 4 → Mat) : Prop :=
  ∀ q : LBond S, D0L (((a0 S : ℝ) : ℂ) * (2 * hS S + 1 : ℕ) ^ q.1.1) 1
    (Qpcomp (hS S) S.mT S.k inN log 1 q.1.1 l) q.1.2.2 (crd S q.1.1 q.1.2.1) + c q.1.2.2 = 0

variable {S} {l : Form0 N (SequenceAverages.N0 S)} {c : Fin 4 → Matrix (Fin N) (Fin N) ℂ}

/-- **The slopes along the layers are the average of a gradient plus a constant**: for a logarithm
with `log 1 = 0`, the block averages of `λ` have the slope `-c` along the layer bonds iff
`Q(1)(D_1λ + c) = 0` (Core `def:operators`(i); `Q_j(1)(D_1λ + c) = D_1Q'_j(1)λ + c` at the spacing
`a_j`, `MultiscaleAverages.Qcomp_one_D0L_add_const`). -/
theorem layerSlopes_iff_Qseq_eq_zero (hlog : log 1 = 0) :
    LayerSlopes S inN log l c ↔
      Qseq S inN log 1 (D0L ((a0 S : ℝ) : ℂ) 1 l + fun μ _ ↦ c μ) = 0 := by
  rw [funext_iff]
  refine forall_congr' fun q ↦ ?_
  rw [Qseq_apply, Qcomp_one_D0L_add_const hlog _ l c _ q.2.1]
  rfl

/-- **Along a layer bond the block average has the slope `-c`**: if `(x, x + e_μ)` of `T^{(j)}` is
a positive bond of the layer `Γ_j`, then `ψ_j(x + e_μ) - ψ_j(x) = -a_jc_μ`. -/
theorem LayerSlopes.add_unit_sub_of_isLayerBond (h : LayerSlopes S inN log l c)
    {j : ℕ} (x : Site (nn (hS S) S.mT S.k j)) (μ : Fin 4)
    (hq : IsLayerBond S (j, levelPoint S j x, μ)) :
    Qpcomp (hS S) S.mT S.k inN log 1 j l (x + unit _ μ) - Qpcomp (hS S) S.mT S.k inN log 1 j l x =
      -((((a0 S : ℝ) : ℂ) * ((2 * hS S + 1 : ℕ) : ℂ) ^ j) • c μ) := by
  have e := h ⟨_, hq⟩
  change D0L _ 1 _ μ (crd S j (levelPoint S j x)) + c μ = 0 at e
  rw [RetainedInteriorStraddling.levelCoordinates S hq.1] at e
  simp only [D0L_apply, D0, Dfw, Pi.one_apply, Ad_one, add_eq_zero_iff_eq_neg] at e
  rw [← smul_neg, ← e, smul_inv_smul₀ (ofReal_a0_mul_pow_ne_zero S j)]

/-- **The block averages have the slope `-c` along the bonds outside `Ω_{j+1}`**: for `j ≤ k` and
a bond `(x, x + e_μ)` of `T^{(j)}` with both ends outside `Ω_{j+1}`,
`ψ_j(x + e_μ) - ψ_j(x) = -a_jc_μ`, for a logarithm with `log 1 = 0`.  By induction on `j`: a bond
with an end in `Ω_j` is a layer bond (`LayerSlopes.add_unit_sub_of_isLayerBond`), and one with both
ends outside `Ω_j` joins two blocks of `T^{(j-1)}` outside `Ω_j`
(`RetainedGauge.levelPoint_ofs_up_add_single_notMem_Ω_succ`), whose means `ψ_j` have the slope
`L(-a_{j-1}c_μ)` (`SequenceOperators.QpStep_one_add_unit_sub`). -/
theorem LayerSlopes.Qpcomp_one_add_unit_sub (hlog : log 1 = 0)
    (h : LayerSlopes S inN log l c) {j : ℕ} (hj : j ≤ S.k)
    (x : Site (nn (hS S) S.mT S.k j)) (μ : Fin 4) (hx : levelPoint S j x ∉ S.Ω (j + 1))
    (hx' : levelPoint S j (x + unit _ μ) ∉ S.Ω (j + 1)) :
    Qpcomp (hS S) S.mT S.k inN log 1 j l (x + unit _ μ) - Qpcomp (hS S) S.mT S.k inN log 1 j l x =
      -((((a0 S : ℝ) : ℂ) * ((2 * hS S + 1 : ℕ) : ℂ) ^ j) • c μ) := by
  induction j with
  | zero =>
    exact h.add_unit_sub_of_isLayerBond x μ
      (isLayerBond_levelPoint S hj hx hx' (Or.inl (S.Ω_zero ▸ Set.mem_univ _)))
  | succ i ih =>
    by_cases hin : levelPoint S (i + 1) x ∈ S.Ω (i + 1) ∨
        levelPoint S (i + 1) (x + unit _ μ) ∈ S.Ω (i + 1)
    · exact h.add_unit_sub_of_isLayerBond x μ (isLayerBond_levelPoint S hj hx hx' hin)
    push Not at hin
    have hi : i < S.k := by omega
    rw [Qpcomp_succ, LinearMap.comp_apply, Mpow_one hlog,
      QpStep_one_add_unit_sub hi _ x μ (-((((a0 S : ℝ) : ℂ) * ((2 * hS S + 1 : ℕ) : ℂ) ^ i) • c μ))
        ?_, smul_neg, smul_smul]
    · congr 2
      ring
    intro d hd i' hi'
    have hz := levelPoint_ofs_up_add_single_notMem_Ω_succ S hi hin.1 hin.2 hd hi'.le
    have hz' := levelPoint_ofs_up_add_single_notMem_Ω_succ S hi hin.1 hin.2 hd hi'
    rw [Nat.cast_succ, Pi.single_add, ← add_assoc, ofs_add_single, one_smul] at hz'
    exact ih hi.le _ hz hz'

/-- **The slopes along the layers vanish**: `c = 0`, for a logarithm with `log 1 = 0`.  At the top
level `Ω_{k+1} = ∅`, so that `ψ_k` has the slope `-c` along every bond of the torus `T^{(k)}`
(`LayerSlopes.Qpcomp_one_add_unit_sub`), and the slopes along a line around the torus sum to
zero. -/
theorem LayerSlopes.eq_zero (hlog : log 1 = 0) (h : LayerSlopes S inN log l c) :
    c = 0 := by
  funext μ
  set n := nn (hS S) S.mT S.k S.k
  set ψ := Qpcomp (hS S) S.mT S.k inN log 1 S.k l
  have hd (x : Site n) : ψ (x + unit n μ) - ψ x =
      -((((a0 S : ℝ) : ℂ) * ((2 * hS S + 1 : ℕ) : ℂ) ^ S.k) • c μ) :=
    LayerSlopes.Qpcomp_one_add_unit_sub hlog h le_rfl x μ (by simp)
      (by simp)
  have e := Finset.sum_range_sub (fun i : ℕ ↦ ψ (i • unit n μ)) n
  simp only [succ_nsmul, hd, Finset.sum_const, Finset.card_range, nsmul_unit_eq_zero, zero_smul,
    sub_self] at e
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_neg, smul_smul, neg_eq_zero, smul_eq_zero] at e
  exact e.resolve_left
    (mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne n)) (ofReal_a0_mul_pow_ne_zero S _))

/-- **The block averages are one constant outside the next domains**: there is `X` with
`ψ_j(x) = X` at every point `x` of `T^{(j)}` outside `Ω_{j+1}`, for every `j ≤ k`, for a logarithm
with `log 1 = 0`.  As `c = 0` (`LayerSlopes.eq_zero`), `ψ_j` has the slopes `0` along the bonds
outside `Ω_{j+1}` (`LayerSlopes.Qpcomp_one_add_unit_sub`); `ψ_k` is constant, and by a downward
induction a point `x` of `T^{(j)}` outside `Ω_{j+1}` lies in the block of its parent `y` of
`T^{(j+1)}`, outside `Ω_{j+1}` with its block (`RetainedGauge.levelPoint_ofs_up_mem_Ω_succ_iff`),
so that `ψ_j(x)` is the mean `ψ_{j+1}(y) = X` (`SequenceOperators.QpStep_one_eq_of_add_unit_eq`). -/
theorem LayerSlopes.exists_Qpcomp_one_eq (hlog : log 1 = 0)
    (h : LayerSlopes S inN log l c) :
    ∃ X : Mat, ∀ j ≤ S.k, ∀ x : Site (nn (hS S) S.mT S.k j), levelPoint S j x ∉ S.Ω (j + 1) →
      Qpcomp (hS S) S.mT S.k inN log 1 j l x = X := by
  have hflat {j : ℕ} (hj : j ≤ S.k) (x : Site (nn (hS S) S.mT S.k j)) (μ : Fin 4)
      (hx : levelPoint S j x ∉ S.Ω (j + 1)) (hx' : levelPoint S j (x + unit _ μ) ∉ S.Ω (j + 1)) :
      Qpcomp (hS S) S.mT S.k inN log 1 j l (x + unit _ μ) =
        Qpcomp (hS S) S.mT S.k inN log 1 j l x := by
    have e := LayerSlopes.Qpcomp_one_add_unit_sub hlog h hj x μ hx hx'
    rwa [h.eq_zero hlog, Pi.zero_apply, smul_zero, neg_zero, sub_eq_zero] at e
  refine ⟨Qpcomp (hS S) S.mT S.k inN log 1 S.k l 0, fun j hj ↦ ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, j + r = S.k := ⟨S.k - j, by omega⟩
  induction r generalizing j with
  | zero =>
    rw [Nat.add_zero] at hr
    subst hr
    intro x _
    have hper (μ : Fin 4) :
        Function.Periodic (Qpcomp (hS S) S.mT S.k inN log 1 S.k l) (unit _ μ) :=
      fun x ↦ hflat hj x μ (by simp) (by simp)
    simpa using periodic_of_periodic_unit hper x 0
  | succ r ih =>
    intro x hx
    have hjk : j < S.k := by omega
    obtain ⟨d, hd, hxd⟩ := parent_offset S hjk x
    set y := parent S j x
    have hy : levelPoint S (j + 1) y ∉ S.Ω (j + 1) := fun hy ↦ hx ((parent_mem_Ω_iff S hjk x).1 hy)
    have e := ih (j + 1) hjk (by omega) y fun hy' ↦ hy (S.Ω_succ _ hy')
    rw [Qpcomp_succ, LinearMap.comp_apply, Mpow_one hlog,
      QpStep_one_eq_of_add_unit_eq _ y ?_ hd, ← hxd] at e
    · exact e
    intro d' μ hd' hd''
    have h1 := (levelPoint_ofs_up_mem_Ω_succ_iff S hjk y hd').not.2 hy
    have h2 := (levelPoint_ofs_up_mem_Ω_succ_iff S hjk y hd'').not.2 hy
    rw [ofs_add_single, one_smul] at h2
    exact hflat hjk.le _ μ h1 h2

/-- **Block averages with the slope `-c` along the layer bonds are constant on `𝐁`, and `c = 0`**
(the geometric step of the proof of the definiteness of `Δ_𝖺(1)`, Supplement
`S-prop:current-terms`(c)), for every sequence and `log 1 = 0`: if along every positive bond
`(y, y + a_je_μ)` of a layer `Γ_j` the block average `ψ_j = Q'_j(1)λ` of the level `j` has the slope
`a_j⁻¹(ψ_j(y + a_je_μ) - ψ_j(y)) = -c_μ`, then `c = 0` and `Q'(1)λ` is constant on `𝐁`.

`c = 0` is `LayerSlopes.eq_zero`, and `ψ_j` is one constant `X` on `T^{(j)} \ Ω_{j+1}`
(`LayerSlopes.exists_Qpcomp_one_eq`), where the points `y ∈ Γ_j` lie.  The Supplement only asserts
that `G(1)⁻¹` is positive; this argument along the layers is ours. -/
theorem LayerSlopes.eq_zero_and_exists_Qpseq_eq_const (hlog : log 1 = 0)
    (h : LayerSlopes S inN log l c) :
    c = 0 ∧ ∃ X, Qpseq S inN log 1 l = fun _ ↦ X := by
  obtain ⟨X, hX⟩ := h.exists_Qpcomp_one_eq hlog
  refine ⟨h.eq_zero hlog, X, funext fun y ↦ ?_⟩
  obtain ⟨⟨j, z⟩, hj, hz⟩ := y
  exact hX j hj _ (by rw [levelPoint_crd S hj hz.1.2]; exact hz.2)

end SequenceOperators

end CoreLean
