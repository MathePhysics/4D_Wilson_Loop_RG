module

public import CoreLean.PolarisationKernel
public import CoreLean.PolarisationCoefficients
public import CoreLean.CoverMoments
public import CoreLean.WilsonLoop.Core.PolarisationDictionary
public import CoreLean.WilsonLoop.Core.TwoPointMoments

/-!
# The polarisation of a part of a family of terms — Core `lem:cell-energy`, "The kernel of the cell"

The polarisation of a family of regular terms (Core `def:polarisation`, `Continuum Limit
Drafts/BALABAN_CORE.tex`) is the second derivative at the trivial data of the sum
`Φ(B) = ∑_{y ∈ T^{(j)}} ∑_{X ∋ y} 𝐄(X, U_j(e^{iB}), y)`.  The proof of Core `lem:cell-energy` uses
the same notion for the terms with the base points `y` in one cell: every term is gauge invariant
and has the bounds of `prop:near-derivatives` by itself, so the coefficients, their symmetry and the
Ward identity of `prop:polarisation` hold for every part of the sum, and the coefficients of the
terms of one base point decay from it.

A part of the sum is given by a finite set `D y` of domains for every point `y` of `T^{(j)}`.

## Main definitions

* `partialPhi S c E D`: the sum of the terms `(y, X)`, `X ∈ D y`, at the minimal configurations;
  `partialForm`, its second derivative at `0`.
* `HasNearBounds c E r A κ δ`: the facts of Core `prop:near-derivatives` for the single terms which
  the polarisation uses: holomorphy and gauge invariance for the data of size `r`, and the bound
  `A e^{−κ d_j(X)} e^{−δ dist(X, B_i)} |B₁| |B₂|` of the second derivative at `0`.
* `IsDecayingCoeff P p C ρ`: coefficients with the Ward identity, the symmetry and the decay from
  the site `p`; they have sums and multiples (`IsDecayingCoeff.add`, `IsDecayingCoeff.smul`), for
  the terms of a cell less the counterterm.
* `partialKernel P p`: the coefficients of a form on the bonds of `T^{(j)}` as a kernel on
  the pairs of bonds, with the site `p` moved to `0`.

## Main statements

* `partialPhi_polDomains`: with all domains, `partialPhi` is upstream's `polPhi`.
* `exists_hasNearBounds`: the terms of upstream's families of regular terms (`RegularTerms`) have
  the facts, with `A = (C / min{α₀, α₁, a})² E₀` (upstream's `near_derivatives`).
* `HasNearBounds.norm_sum_iteratedFDeriv_single_le`: the terms of one base point, summed over the
  domains.
* `HasNearBounds.norm_partialForm_single_le`: the decay from the base points.  For base points in
  a set `Y` within the block size `M` of a site `p`, the form at the fields of two single bonds
  is at most `C |Y| A e^{−ρ(|b₋ − p| + |b'₋ − p|)}`, `2ρ ≤ δ`, `2ρM ≤ 1`.
* `HasNearBounds.exists_isDecayingCoeff`: for a simple group the coefficients `P(b, b')` of the
  form, with this decay, the symmetry and the Ward identity (`IsDecayingCoeff`);
  `eq_of_sum_mul_trace_eq`, their uniqueness (the general form of upstream's
  `WardData.coefficients_unique`).
  `HasNearBounds.exists_wardCoefficients`: without the decay, for any set of domains.
  `exists_coefficients`: the same with the trace representation written out.
* `IsDecayingCoeff.isCellKernel_of_perm`: if the coefficients are invariant under the permutations
  of the coordinates about `p` (`bondPermAbout`), the kernel is the kernel of a cell
  (`IsCellKernel`); `IsDecayingCoeff.isCellKernel`, the same for a form which is invariant.  For
  the cells of `lem:cell-energy` this is proved in `Core/PartialCovariance.lean`.

## Implementation notes

* The facts `HasNearBounds` for a family of regular terms with the constants `α₀, α₁, E₀` are in
  `Core/FamilyNearBounds.lean` (`exists_hasNearBounds_toTermFamily`), with the constant
  `A = (C / min{α₀, α₁, a})² E₀`.
* **The powers of `M`.**  For the `M⁴` base points of a cell the constant is `C M⁴ A` with `C`
  a number which depends on the group only; `M` enters besides only through the rate `ρ`.
* The decay is proved for every base point by itself; upstream's `polarisation_decay` bounds the sum
  over all base points by the distance of the two bonds.
* **The permutations.**  In the Core the kernel of the cell contains the terms of all domains.  A
  permutation of the coordinates about the centre of the cell is one about `0` followed by a
  translation of the grid, and the single terms are covariant under these
  (`def:regular-terms`(v)) for the domains in less than half the torus only.  A part of the sum may
  leave out the other domains, as the sum `𝔈_□` of `eq:cell-energy` does.

## References

* Core `lem:cell-energy` and its proof, `def:polarisation`, `prop:polarisation`,
  `prop:near-derivatives`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge
  MultiscaleAverages Polarisation Matrix

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable (S : SeqDom) {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}

/-! ### A part of the sum -/

/-- **A part of the sum of the terms at the minimal configurations** (Core `lem:cell-energy`, the
proof, "The kernel of the cell"): `Φ_D(B) = ∑_y ∑_{X ∈ D y} 𝐄(X, U_j(e^{iB}), y)`, for a finite set
`D y` of domains for every point `y` of `T^{(j)}`. -/
def partialPhi (c : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S)
    (D : Site (nn (hS S) S.mT S.k j) → Finset (Set (Tor (ellT S.L S.mT))))
    (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) : ℂ :=
  ∑ y, ∑ X ∈ D y, nearTerm c E X (levelPoint S j y) B

/-- **The polarisation of a part of the terms**, the second derivative of `partialPhi` at `0`. -/
def partialForm (c : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S)
    (D : Site (nn (hS S) S.mT S.k j) → Finset (Set (Tor (ellT S.L S.mT))))
    (B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) : ℂ :=
  iteratedFDeriv ℂ 2 (partialPhi S c E D) 0 ![B₁, B₂]

/-- The trace representation of a form on matrix-valued fields (Core
`def:polarisation`(ii), `lem:cell-energy`). Each ordered pair of bonds contributes the
trace of the product of its two entries, multiplied by its scalar coefficient. -/
def HasTraceCoefficients {ι : Type*} [Fintype ι] {V : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ)}
    (F : (ι → V) → (ι → V) → ℂ) (T : ι → ι → ℂ) : Prop :=
  ∀ B₁ B₂, F B₁ B₂ = ∑ b, ∑ b', T b b' * Matrix.trace
    ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))

/-- With all the domains of a point, the sum is the function `Φ` of `def:polarisation`. -/
theorem partialPhi_polDomains (c : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S) :
    partialPhi S c E (fun y ↦ polDomains S hj (levelPoint S j y)) = polPhi S c E :=
  (polPhi_eq_sum S c E).symm

variable {S}

/-- **The facts of the single terms at the minimal configurations** (Core `prop:near-derivatives`
for the sequence with `Ω₁ = ⋯ = Ω_j = 𝕋`): for every point `y` of `T^{(j)}` and every domain
`X ∋ y`, the term `B ↦ 𝐄(X, U_j(e^{iB}), y)` is holomorphic for `‖B‖ < r`, takes equal values at the
data of size `r` which are related by a complex gauge transformation of size `r`, and its second
derivative at `0` has the bound `A e^{−κ d_j(X)} e^{−δ dist(X, B_i)} |B₁| |B₂|`, `i = 1, 2`. -/
structure HasNearBounds (c : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S)
    (r A κ δ : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < r
  /-- The constant of the bound is nonnegative. -/
  nonneg : 0 ≤ A
  /-- The terms are holomorphic (`prop:near-derivatives`(ii)). -/
  analyticAt : ∀ y, ∀ X ∈ polDomains S hj (levelPoint S j y), ∀ B, ‖B‖ < r →
    AnalyticAt ℂ (nearTerm c E X (levelPoint S j y)) B
  /-- The terms are gauge invariant (`prop:near-derivatives`(iii)). -/
  gauge_eq : ∀ y, ∀ X ∈ polDomains S hj (levelPoint S j y),
    ∀ (lam : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → G.lieCSubmodule hG)
      (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG), ‖lam‖ ≤ r → ‖B‖ ≤ r →
      ∀ W : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
        (∀ cb, (W cb : Matrix (Fin N) (Fin N) ℂ) = TvB _ (liftL hG lam) (dataL hG _ B) cb) →
        nearTerm c E X (levelPoint S j y) W = nearTerm c E X (levelPoint S j y) B
  /-- The bound of the second derivatives (`prop:near-derivatives`(ii)). -/
  norm_le : ∀ y, ∀ X ∈ polDomains S hj (levelPoint S j y),
    ∀ (v : Fin 2 → LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) (i : Fin 2),
      ‖iteratedFDeriv ℂ 2 (nearTerm c E X (levelPoint S j y)) 0 v‖ ≤
        A * Real.exp (-κ * linearSize S j X) *
          Real.exp (-δ * supportDist (zoneT S Q univ j hj) X j (v i)) * ∏ i, ‖v i‖

/-- **The terms of a family of regular terms have the facts of `prop:near-derivatives`** (upstream's
`near_derivatives` with `Z = 𝕋`): there are numbers `a, c₀, C₀, δ > 0`, which depend on the numbers
`P₀` only, such that every family with the constants `(α₀, α₁, E₀, κ)` has them with the radius
`c₀ m` and the constant `(C₀ / m)² E₀`, `m = min{α₀, α₁, a}`. -/
theorem exists_hasNearBounds (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a c₀ C₀ δ : ℝ, 0 < a ∧ 0 < c₀ ∧ 0 < C₀ ∧ 0 < δ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {α₀ α₁ E₀ κ : ℝ},
      0 < α₀ → 0 < α₁ → 0 ≤ E₀ → ∀ T : RegularTerms (S := S) Q j α₀ α₁ E₀ κ,
      HasNearBounds c T.E (c₀ * min (min α₀ a) (min α₁ a))
        ((C₀ / min (min α₀ a) (min α₁ a)) ^ 2 * E₀) κ δ := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, -, hc₂₀, hC₂₀, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₂₀ / 32, C₂₀, P₀.δ / 2, ha₆, by positivity, hC₂₀, half_pos P₀.δ_pos, ?_⟩
  intro S Q hSL hSame hϱ hM hβd j hj1 hj c α₀ α₁ E₀ κ hα₀ hα₁ hE₀ T
  have hα₀' : 0 < min α₀ a₆ := lt_min hα₀ ha₆
  have hα₁' : 0 < min α₁ a₆ := lt_min hα₁ ha₆
  have hm : 0 < min (min α₀ a₆) (min α₁ a₆) := lt_min hα₀' hα₁'
  set m := min (min α₀ a₆) (min α₁ a₆)
  have hcm : 0 < c₂₀ * m := mul_pos hc₂₀ hm
  obtain ⟨-, -, hterms⟩ := hND S Q hSL hSame hϱ hM hβd (n := j) (j := j) hj hj1 le_rfl (Z := univ)
    (isCubeUnion_univ S S.mM (j - 1)) c
  have key := fun (y : Site (nn (hS S) S.mT S.k j)) (X : Set (Tor (ellT S.L S.mT)))
      (hX : X ∈ polDomains S hj (levelPoint S j y)) ↦
    hterms ((mem_polDomains S hj _ X).1 hX).1 (fun _ _ w hw ↦ absurd (mem_univ w) hw) hα₀' hα₁'
      (min_le_right _ _) (min_le_right _ _)
      (T.mono (min_le_left α₀ a₆) (min_le_left α₁ a₆)).toOldFamily
      (levelPoint S j y) ⟨levelPoint_mem_lattice S hj y, ((mem_polDomains S hj _ X).1 hX).2⟩
  refine ⟨by positivity, by positivity, fun y X hX B hB ↦ ?_,
    fun y X hX lam B hlam hB W hW ↦ ?_, fun y X hX v i ↦ ?_⟩
  · obtain ⟨-, -, hAn, -⟩ := key y X hX
    exact (hAn B (hB.trans_le (by nlinarith))).1
  · obtain ⟨-, -, -, -, -, hinv, -⟩ := key y X hX
    exact hinv lam B (hlam.trans_eq (by ring)) (hB.trans_eq (by ring)) W hW
  · obtain ⟨-, -, -, hDer, -⟩ := key y X hX
    refine (hDer 2 (by norm_num) (by norm_num) 0 (by rw [norm_zero]; exact hcm.le) v i).trans_eq ?_
    rw [mul_assoc (_ ^ 2) E₀]

namespace HasNearBounds

variable {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S} {r A κ δ : ℝ}
  {D : Site (nn (hS S) S.mT S.k j) → Finset (Set (Tor (ellT S.L S.mT)))}

/-- The form of a part is the sum of the second derivatives of its terms. -/
theorem partialForm_eq_sum (h : HasNearBounds c E r A κ δ)
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y))
    (B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    partialForm S c E D B₁ B₂ = ∑ y, ∑ X ∈ D y,
      iteratedFDeriv ℂ 2 (nearTerm c E X (levelPoint S j y)) 0 ![B₁, B₂] := by
  have hcd : ∀ y, ∀ X ∈ D y, ContDiffAt ℂ 2 (nearTerm c E X (levelPoint S j y)) 0 :=
    fun y X hX ↦ (h.analyticAt y X (hD y hX) 0 (by simpa using h.pos)).contDiffAt
  unfold partialForm partialPhi
  rw [iteratedFDeriv_finsetSum_apply fun y _ ↦ ContDiffAt.sum fun X hX ↦ hcd y X hX,
    sum_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [iteratedFDeriv_finsetSum_apply (hcd y), sum_apply]

/-- **The bound of a term at the fields of two single bonds** (Core, the proof of
`prop:polarisation`(i)): `A e² e^{−ρ(|b₋ − y| + |b'₋ − y|)/a_j} e^{−(κ − 1) d_j(X)} |Z| |Z'|`, for
`2ρ ≤ δ` and `2ρM ≤ 1`. -/
theorem norm_iteratedFDeriv_single_le [DecidableEq (LBond (zoneT S Q univ j hj))]
    (h : HasNearBounds c E r A κ δ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρδ : 2 * ρ ≤ δ)
    (hρM : 2 * ρ * (S.L : ℝ) ^ S.mM ≤ 1) {y : Site (nn (hS S) S.mT S.k j)}
    {X : Set (Tor (ellT S.L S.mT))} (hX : X ∈ polDomains S hj (levelPoint S j y))
    (b b' : LBond (zoneT S Q univ j hj)) (Z Z' : G.lieCSubmodule hG) :
    ‖iteratedFDeriv ℂ 2 (nearTerm c E X (levelPoint S j y)) 0 ![Pi.single b Z, Pi.single b' Z']‖ ≤
      A * Real.exp 2 * Real.exp (-ρ * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j +
          dist (levelPoint S j y) b'.val.2.1 / sp S.L S.k j)) *
        Real.exp (-(κ - 1) * linearSize S j X) * (‖Z‖ * ‖Z'‖) := by
  have hA := h.nonneg
  by_cases hZ : Z = 0
  · rw [hZ, Pi.single_zero, ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) rfl, norm_zero]
    positivity
  by_cases hZ' : Z' = 0
  · rw [hZ', Pi.single_zero, ContinuousMultilinearMap.map_coord_zero _ (1 : Fin 2) rfl, norm_zero]
    positivity
  obtain ⟨hXd, hyX⟩ := (mem_polDomains S hj _ X).1 hX
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hd0 : 0 ≤ linearSize S j X := by
    rw [linearSize_eq_size S hj]
    exact size_nonneg (gridSide_pos S S.mM j) _
  -- the distance of `X` from a bond is at least that of the base point less the diameter of `X`
  have hdist : ∀ (b₀ : LBond (zoneT S Q univ j hj)) {Z₀ : G.lieCSubmodule hG}, Z₀ ≠ 0 →
      dist (levelPoint S j y) b₀.val.2.1 / sp S.L S.k j -
          (S.L : ℝ) ^ S.mM * (linearSize S j X + 2) ≤
        supportDist (zoneT S Q univ j hj) X j (Pi.single b₀ Z₀) := fun b₀ Z₀ hZ₀ ↦ by
    have hy0 : levelPoint S j y ∈ (zoneT S Q univ j hj).TL 0 :=
      SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S hj y)
    have hx : (zoneT S Q univ j hj).ef (crd (zoneT S Q univ j hj) 0 (levelPoint S j y)) ∈ X := by
      rw [BlockFormDirichlet.LayerBump.ef_crd0 (zoneT S Q univ j hj) hy0]
      exact hyX
    have := supportDist_ge_point (zoneT S Q univ j hj) X j (Pi.single b₀ Z₀)
      (fun z hz z' hz' ↦ dist_le_linearSize S hj hXd hz hz') hyX
      ⟨_, b₀, hx, by simpa using hZ₀⟩ (cb₀ := b₀)
      fun cb hcb ↦ by_contra fun hne ↦ hcb (Pi.single_eq_of_ne hne _)
    refine le_trans (le_of_eq ?_) this
    change _ = _ / sp S.L S.k j
    rw [sub_div]
    congr 1
    unfold gridSide
    push_cast
    field_simp
  have h₁ := hdist b hZ
  have h₂ := hdist b' hZ'
  have hb₁ := h.norm_le y X hX ![Pi.single b Z, Pi.single b' Z'] 0
  have hb₂ := h.norm_le y X hX ![Pi.single b Z, Pi.single b' Z'] 1
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.norm_single]
    at hb₁ hb₂
  set s₁ := supportDist (zoneT S Q univ j hj) X j (Pi.single b Z)
  set s₂ := supportDist (zoneT S Q univ j hj) X j (Pi.single b' Z')
  set t₁ := dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j
  set t₂ := dist (levelPoint S j y) b'.val.2.1 / sp S.L S.k j
  set d := linearSize S j X
  -- the larger of the two distances is at least their mean
  have hmax : ∀ s, 0 ≤ s → s₁ + s₂ ≤ 2 * s →
      A * Real.exp (-κ * d) * Real.exp (-δ * s) * (‖Z‖ * ‖Z'‖) ≤
        A * Real.exp 2 * Real.exp (-ρ * (t₁ + t₂)) * Real.exp (-(κ - 1) * d) * (‖Z‖ * ‖Z'‖) := by
    intro s hs hs₂
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
    have e₁ : 2 * ρ * s ≤ δ * s := mul_le_mul_of_nonneg_right hρδ hs
    have e₂ : 2 * ρ * (S.L : ℝ) ^ S.mM * (d + 2) ≤ 1 * (d + 2) :=
      mul_le_mul_of_nonneg_right hρM (by linarith)
    have e₃ : ρ * (t₁ + t₂ - 2 * ((S.L : ℝ) ^ S.mM * (d + 2))) ≤ ρ * (2 * s) :=
      mul_le_mul_of_nonneg_left (by linarith) hρ
    linarith
  rcases le_total s₁ s₂ with hs | hs
  · exact hb₂.trans (hmax s₂ (supportDist_nonneg _ _ _ _) (by linarith))
  · exact hb₁.trans (hmax s₁ (supportDist_nonneg _ _ _ _) (by linarith))

/-- **The bound of the terms of one base point at the fields of two single bonds** (Core, the proof
of `prop:polarisation`(i)): the sum over a part `D y` of the domains of `y` is at most
`C A e^{−ρ(|b₋ − y| + |b'₋ − y|)/a_j} |Z| |Z'|`, for `2ρ ≤ δ`, `2ρM ≤ 1` and `κ` beyond the
threshold of `prop:polarisation`, by `eq:domain-sum`. -/
theorem norm_sum_iteratedFDeriv_single_le [DecidableEq (LBond (zoneT S Q univ j hj))]
    (h : HasNearBounds c E r A κ δ) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρδ : 2 * ρ ≤ δ) (hρM : 2 * ρ * (S.L : ℝ) ^ S.mM ≤ 1)
    {y : Site (nn (hS S) S.mT S.k j)} (hD : D y ⊆ polDomains S hj (levelPoint S j y))
    (b b' : LBond (zoneT S Q univ j hj)) (Z Z' : G.lieCSubmodule hG) :
    ‖∑ X ∈ D y, iteratedFDeriv ℂ 2 (nearTerm c E X (levelPoint S j y)) 0
        ![Pi.single b Z, Pi.single b' Z']‖ ≤
      Real.exp 2 * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) * A *
        Real.exp (-ρ * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j +
          dist (levelPoint S j y) b'.val.2.1 / sp S.L S.k j)) * (‖Z‖ * ‖Z'‖) := by
  have hA := h.nonneg
  generalize hBd : (2 : ℝ) ^ 8 * (2 ^ (6 * 2 ^ 10) + 1) = Bd
  set e := Real.exp (-ρ * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j +
    dist (levelPoint S j y) b'.val.2.1 / sp S.L S.k j))
  calc _ ≤ ∑ X ∈ D y, A * Real.exp 2 * e *
            Real.exp (-(κ - 1) * linearSize S j X) * (‖Z‖ * ‖Z'‖) :=
        norm_sum_le_of_le _ fun X hX ↦
          h.norm_iteratedFDeriv_single_le hρ hρδ hρM (hD hX) b b' Z Z'
    _ ≤ ∑ X ∈ polDomains S hj (levelPoint S j y), A * Real.exp 2 * e *
            Real.exp (-(κ - 1) * linearSize S j X) * (‖Z‖ * ‖Z'‖) :=
        Finset.sum_le_sum_of_subset_of_nonneg hD fun _ _ _ ↦ by positivity
    _ = A * Real.exp 2 * e * (∑ X ∈ polDomains S hj (levelPoint S j y),
            Real.exp (-(κ - 1) * linearSize S j X)) * (‖Z‖ * ‖Z'‖) := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ A * Real.exp 2 * e * Bd * (‖Z‖ * ‖Z'‖) := by
        gcongr
        exact (domain_sum_point S hj (by linarith) _).trans_eq hBd
    _ = _ := by ring

/-- **The decay of the form of a part from its base points** (Core `lem:cell-energy`, the proof,
(Dec)): if the base points of the part lie in the set `Y` of points within the block size `M` of
the site `p` of `T^{(j)}`, the form at the fields of two single bonds is at most
`C |Y| A e^{−ρ(|b₋ − p| + |b'₋ − p|)/a_j} |Z| |Z'|`, for `2ρ ≤ δ`, `2ρM ≤ 1` and `κ` beyond
the threshold of `prop:polarisation`. -/
theorem norm_partialForm_single_le [DecidableEq (LBond (zoneT S Q univ j hj))]
    (h : HasNearBounds c E r A κ δ) (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y))
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρδ : 2 * ρ ≤ δ)
    (hρM : 2 * ρ * (S.L : ℝ) ^ S.mM ≤ 1) {Y : Finset (Site (nn (hS S) S.mT S.k j))}
    (hY : ∀ y, y ∉ Y → D y = ∅) {p : Site (nn (hS S) S.mT S.k j)}
    (hp : ∀ y ∈ Y, dist (levelPoint S j y) (levelPoint S j p) / sp S.L S.k j ≤ (S.L : ℝ) ^ S.mM)
    (b b' : LBond (zoneT S Q univ j hj)) (Z Z' : G.lieCSubmodule hG) :
    ‖partialForm S c E D (Pi.single b Z) (Pi.single b' Z')‖ ≤
      Real.exp 3 * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) * Y.card * A *
        Real.exp (-ρ * (dist (levelPoint S j p) b.val.2.1 / sp S.L S.k j +
          dist (levelPoint S j p) b'.val.2.1 / sp S.L S.k j)) * (‖Z‖ * ‖Z'‖) := by
  have hA := h.nonneg
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  generalize hBd : (2 : ℝ) ^ 8 * (2 ^ (6 * 2 ^ 10) + 1) = Bd
  have hBd0 : 0 ≤ Bd := hBd ▸
    mul_nonneg (pow_nonneg zero_le_two _) (add_nonneg (pow_nonneg zero_le_two _) zero_le_one)
  set t := dist (levelPoint S j p) b.val.2.1 / sp S.L S.k j +
    dist (levelPoint S j p) b'.val.2.1 / sp S.L S.k j with ht
  -- the terms of one base point
  have hy : ∀ y ∈ Y, ‖∑ X ∈ D y, iteratedFDeriv ℂ 2 (nearTerm c E X (levelPoint S j y)) 0
      ![Pi.single b Z, Pi.single b' Z']‖ ≤
        Real.exp 3 * Bd * A * Real.exp (-ρ * t) * (‖Z‖ * ‖Z'‖) := by
    intro y hyY
    have htri : ∀ b₀ : LBond (zoneT S Q univ j hj),
        dist (levelPoint S j p) b₀.val.2.1 / sp S.L S.k j ≤
          (S.L : ℝ) ^ S.mM + dist (levelPoint S j y) b₀.val.2.1 / sp S.L S.k j := fun b₀ ↦ by
      refine le_trans ?_ (add_le_add_left (hp y hyY) _)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (dist_triangle_left _ _ _) hsp.le
    have hexp : Real.exp 2 * Real.exp (-ρ * (dist (levelPoint S j y) b.val.2.1 / sp S.L S.k j +
        dist (levelPoint S j y) b'.val.2.1 / sp S.L S.k j)) ≤
          Real.exp 3 * Real.exp (-ρ * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (add_le_add (htri b) (htri b')) hρ
      rw [← ht] at this
      linarith
    refine (h.norm_sum_iteratedFDeriv_single_le hκ hρ hρδ hρM (hD y) b b' Z Z').trans ?_
    rw [hBd]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp
      (mul_nonneg hBd0 hA)) (by positivity : 0 ≤ ‖Z‖ * ‖Z'‖)).trans_eq ?_) <;> ring
  rw [h.partialForm_eq_sum hD, ← Finset.sum_subset Y.subset_univ fun y _ hyY ↦ by
    rw [hY y hyY, Finset.sum_empty]]
  refine (norm_sum_le_of_le _ hy).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- **The data of `lem:ward` for a part of the terms** (Core `lem:cell-energy`, the proof, (W)):
every term is holomorphic and invariant by itself. -/
theorem exists_wardData (h : HasNearBounds c E r A κ δ) (hGc : IsClosed G.mats)
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y)) :
    ∃ W : Ward.WardData (Matrix (Fin N) (Fin N) ℂ) (LBond (zoneT S Q univ j hj))
        (Site (SequenceAverages.N0 (zoneT S Q univ j hj))),
      W.mn = bondMinus _ ∧ W.pl = bondPlus _ ∧ W.gc = G.lieCSubmodule hG ∧
      ∀ (n : ℕ) (v : Fin n → LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG),
        W.D n (fun i ↦ dataL hG _ (v i)) = iteratedFDeriv ℂ n (partialPhi S c E D) 0 v :=
  ward_of_invariance G hGc hG (zoneT S Q univ j hj) (partialPhi S c E D) h.pos h.pos
    (fun B hB ↦ Finset.analyticAt_fun_sum _ fun y _ ↦ Finset.analyticAt_fun_sum _ fun X hX ↦
      h.analyticAt y X (hD y hX) B hB)
    fun lam B hlam hB W hW ↦ Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun X hX ↦
      h.gauge_eq y X (hD y hX) lam B hlam hB W hW

end HasNearBounds

/-! ### The coefficients -/

/-- **A coefficient matrix of the bonds of `T^{(j)}` which decays from a site `p`** (Core
`lem:cell-energy`, the proof, (W), (S), (Dec)): it satisfies the Ward identity
`∑_b P(b, b') (dλ)(b) = 0`, is symmetric, and is at most
`C e^{−ρ(|b₋ − p| + |b'₋ − p|)/a_j}`. -/
structure IsDecayingCoeff (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ)
    (p : Site (nn (hS S) S.mT S.k j)) (C ρ : ℝ) : Prop where
  /-- (W), the Ward identity. -/
  ward : ∀ (lam : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → ℂ) b',
    ∑ b, P b b' * (lam (bondPlus _ b) - lam (bondMinus _ b)) = 0
  /-- (S), the symmetry. -/
  symm : ∀ b b', P b b' = P b' b
  /-- (Dec), the decay from `p`. -/
  norm_le : ∀ b b', ‖P b b'‖ ≤
    C * Real.exp (-ρ * (dist (levelPoint S j p) b.val.2.1 / sp S.L S.k j +
      dist (levelPoint S j p) b'.val.2.1 / sp S.L S.k j))

namespace IsDecayingCoeff

variable {P P' : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
  {p : Site (nn (hS S) S.mT S.k j)} {C C' ρ : ℝ}

/-- The sum of two coefficient matrices which decay from `p`. -/
theorem add (h : IsDecayingCoeff P p C ρ) (h' : IsDecayingCoeff P' p C' ρ) :
    IsDecayingCoeff (P + P') p (C + C') ρ where
  ward lam b' := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h.ward, h'.ward, add_zero]
  symm b b' := by simp only [Pi.add_apply, h.symm b b', h'.symm b b']
  norm_le b b' := (norm_add_le _ _).trans <|
    (add_le_add (h.norm_le b b') (h'.norm_le b b')).trans_eq (add_mul _ _ _).symm

/-- A multiple of a coefficient matrix which decays from `p`. -/
theorem smul (h : IsDecayingCoeff P p C ρ) (z : ℂ) :
    IsDecayingCoeff (z • P) p (‖z‖ * C) ρ where
  ward lam b' := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h.ward, mul_zero]
  symm b b' := by simp only [Pi.smul_apply, h.symm b b']
  norm_le b b' := by
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.norm_le b b') (norm_nonneg z)

end IsDecayingCoeff

omit [NeZero N] in
/-- **The coefficients of a form are unique** (Core `def:polarisation`(ii)): two coefficient
matrices with the same trace-form sums on the fields with values in `𝔤^c` agree, if `𝔤^c ≠ 0`. -/
theorem eq_of_sum_mul_trace_eq {ι : Type*} [Fintype ι] {T : Matrix (Fin N) (Fin N) ℂ}
    (hT : T ∈ G.lieCSubmodule hG) (hT0 : T ≠ 0) {P P' : ι → ι → ℂ}
    (h : ∀ B₁ B₂ : ι → G.lieCSubmodule hG,
      ∑ b, ∑ b', P b b' *
          trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ)) =
        ∑ b, ∑ b', P' b b' *
          trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))) :
    P = P' := by
  classical
  have htr : trace (T * Tᴴ) ≠ 0 := fun h ↦ hT0 (trace_mul_conjTranspose_self_eq_zero_iff.1 h)
  funext b b'
  have := h (Pi.single b ⟨T, hT⟩) (Pi.single b' ⟨Tᴴ, GaugeGroup.conjTranspose_mem_lieC hT⟩)
  rw [sum_sum_mul_trace_single, sum_sum_mul_trace_single] at this
  exact mul_right_cancel₀ htr this

omit [NeZero N] in
/-- The coefficients of a form which is invariant under a permutation of the bonds are invariant
(Core `prop:polarisation`(ii)), by their uniqueness. -/
theorem coeff_apply_equiv {ι : Type*} [Fintype ι] {T : Matrix (Fin N) (Fin N) ℂ}
    (hT : T ∈ G.lieCSubmodule hG) (hT0 : T ≠ 0) {P : ι → ι → ℂ}
    {F : (ι → G.lieCSubmodule hG) → (ι → G.lieCSubmodule hG) → ℂ}
    (hF : ∀ B₁ B₂, F B₁ B₂ = ∑ b, ∑ b', P b b' *
      trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ)))
    (e : ι ≃ ι) (he : ∀ B₁ B₂, F (B₁ ∘ e) (B₂ ∘ e) = F B₁ B₂) (b b' : ι) :
    P (e b) (e b') = P b b' := by
  have h := eq_of_sum_mul_trace_eq hT hT0 (P := fun b b' ↦ P (e.symm b) (e.symm b')) (P' := P)
    fun B₁ B₂ ↦ by
      rw [← hF B₁ B₂, ← he, hF]
      exact Fintype.sum_equiv e.symm _ _ fun b ↦ Fintype.sum_equiv e.symm _ _ fun b' ↦ by simp
  simpa using (congrFun₂ h (e b) (e b')).symm

/-- **The coefficients of a part of the terms**, without a decay (Core `def:polarisation`(ii),
`prop:polarisation`(ii), (iii)): for a simple group the form of a part of the terms is
`∑_{b, b'} P(b, b') Tr B₁(b) B₂(b')` with coefficients which satisfy the Ward identity and are
symmetric. -/
theorem HasNearBounds.exists_wardCoefficients {hG : G.LieInput} {Q : PairSetting hG S}
    {hj : j ≤ S.k} {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S} {r A κ δ : ℝ}
    {D : Site (nn (hS S) S.mT S.k j) → Finset (Set (Tor (ellT S.L S.mT)))}
    (h : HasNearBounds c E r A κ δ) (hGc : IsClosed G.mats) (hsimple : SimpleLie hG)
    (hD : ∀ y, D y ⊆ polDomains S hj (levelPoint S j y)) :
    ∃ P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
      HasTraceCoefficients (partialForm S c E D) P ∧
      (∀ (lam : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → ℂ) b',
        ∑ b, P b b' * (lam (bondPlus _ b) - lam (bondMinus _ b)) = 0) ∧
      ∀ b b', P b b' = P b' b := by
  classical
  obtain ⟨hirr, X₀, hX₀, Y₀, hY₀, hXY⟩ := hsimple
  have hstar : ∀ X ∈ G.lieCSubmodule hG, Xᴴ ∈ G.lieCSubmodule hG := fun X hX ↦
    GaugeGroup.conjTranspose_mem_lieC hX
  -- a hermitian `T ∈ 𝔤^c`, `T ≠ 0`
  obtain ⟨T, hT, hT0, hTh⟩ := exists_herm _ hstar hX₀ fun h ↦ hXY (by rw [h]; simp)
  have htr : trace (T * Tᴴ) ≠ 0 := fun h ↦ hT0 (trace_mul_conjTranspose_self_eq_zero_iff.1 h)
  obtain ⟨W, hWmn, hWpl, hWgc, hWD⟩ := h.exists_wardData hGc hD
  have hform : ∀ B₁ B₂, partialForm S c E D B₁ B₂ = W.D 2 ![dataL hG _ B₁, dataL hG _ B₂] :=
    fun B₁ B₂ ↦ by rw [← dataL_two, hWD]; rfl
  have hperf : W.Perfect :=
    W.perfect_of_simple (hWgc ▸ hirr) ⟨X₀, hWgc ▸ hX₀, Y₀, hWgc ▸ hY₀, hXY⟩
  have hstarW : ∀ X ∈ W.gc, Xᴴ ∈ W.gc := fun X hX ↦ hWgc ▸ hstar X (hWgc ▸ hX)
  obtain ⟨P, hP⟩ := W.D2_coefficients hperf hstarW (hWgc ▸ hirr)
  refine ⟨P, fun B₁ B₂ ↦ ?_, fun lam b' ↦ ?_, W.coefficients_symm hstarW (hWgc ▸ hT) hT0 hP⟩
  · rw [hform, hP _ _ (fun b ↦ by rw [hWgc]; exact (B₁ b).2) fun b ↦ by rw [hWgc]; exact (B₂ b).2]
    rfl
  · have := W.coefficients_ward hperf (hWgc ▸ hT) (by rwa [hTh] at htr) hP lam b'
    rwa [hWpl, hWmn] at this

/-- **The coefficients of a part of the terms** (Core `lem:cell-energy`, the proof, "The kernel of
the cell"): for a simple group there is a number `C`, which depends on the group only, such that the
form of every part with the base points in a set `Y` within the block size `M` of a site `p` is
`∑_{b, b'} P(b, b') Tr B₁(b) B₂(b')` with coefficients which satisfy the Ward identity, are
symmetric and decay from `p` with the constant `C |Y| A` and every rate `ρ` with `2ρ ≤ δ` and
`2ρM ≤ 1`. -/
theorem HasNearBounds.exists_isDecayingCoeff (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hsimple : SimpleLie hG) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}
      {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S} {r A κ δ : ℝ}
      {D : Site (nn (hS S) S.mT S.k j) → Finset (Set (Tor (ellT S.L S.mT)))},
      HasNearBounds c E r A κ δ → (∀ y, D y ⊆ polDomains S hj (levelPoint S j y)) →
      2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ →
      ∀ {ρ : ℝ}, 0 ≤ ρ → 2 * ρ ≤ δ → 2 * ρ * (S.L : ℝ) ^ S.mM ≤ 1 →
      ∀ {Y : Finset (Site (nn (hS S) S.mT S.k j))}, (∀ y, y ∉ Y → D y = ∅) →
      ∀ {p : Site (nn (hS S) S.mT S.k j)},
        (∀ y ∈ Y, dist (levelPoint S j y) (levelPoint S j p) / sp S.L S.k j ≤ (S.L : ℝ) ^ S.mM) →
      ∃ P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
        HasTraceCoefficients (partialForm S c E D) P ∧
        IsDecayingCoeff P p (C * Y.card * A) ρ := by
  classical
  obtain ⟨-, X₀, hX₀, Y₀, hY₀, hXY⟩ := id hsimple
  have hstar : ∀ X ∈ G.lieCSubmodule hG, Xᴴ ∈ G.lieCSubmodule hG := fun X hX ↦
    GaugeGroup.conjTranspose_mem_lieC hX
  -- a hermitian `T ∈ 𝔤^c`, `T ≠ 0`
  obtain ⟨T, hT, hT0, hTh⟩ := exists_herm _ hstar hX₀ fun h ↦ hXY (by rw [h]; simp)
  have htr : trace (T * Tᴴ) ≠ 0 := fun h ↦ hT0 (trace_mul_conjTranspose_self_eq_zero_iff.1 h)
  have hTn : 0 < ‖T‖ := norm_pos_iff.2 hT0
  have htrn : 0 < ‖trace (T * Tᴴ)‖ := norm_pos_iff.2 htr
  refine ⟨Real.exp 3 * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) * (‖T‖ ^ 2 / ‖trace (T * Tᴴ)‖),
    mul_pos (mul_pos (Real.exp_pos _) (mul_pos (pow_pos two_pos _)
      (add_pos (pow_pos two_pos _) one_pos))) (by positivity), ?_⟩
  intro S Q j hj c E r A κ δ D h hD hκ ρ hρ hρδ hρM Y hY p hp
  obtain ⟨P, hPL, hward, hsymm⟩ := h.exists_wardCoefficients hGc hsimple hD
  refine ⟨P, hPL, hward, hsymm, fun b b' ↦ ?_⟩
  · have hdec := h.norm_partialForm_single_le hD hκ hρ hρδ hρM hY hp b b'
      ⟨T, hT⟩ ⟨Tᴴ, hstar _ hT⟩
    have hn : ‖(⟨Tᴴ, hstar _ hT⟩ : G.lieCSubmodule hG)‖ = ‖T‖ := l2_opNorm_conjTranspose T
    rw [hPL _ _, sum_sum_mul_trace_single, norm_mul, hn,
      show ‖(⟨T, hT⟩ : G.lieCSubmodule hG)‖ = ‖T‖ from rfl] at hdec
    generalize (2 : ℝ) ^ (6 * 2 ^ 10) = z at hdec ⊢
    refine ((le_div_iff₀ htrn).2 hdec).trans_eq ?_
    ring

/-- `HasNearBounds.exists_isDecayingCoeff` with the trace representation written out (upstream's
statement, used by `exists_cellKernel`). -/
theorem exists_coefficients (hG : G.LieInput) (hGc : IsClosed G.mats) (hsimple : SimpleLie hG) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}
      {c : ZoneChart S Q univ j hj} {E : TermFamily (N := N) S} {r A κ δ : ℝ}
      {D : Site (nn (hS S) S.mT S.k j) → Finset (Set (Tor (ellT S.L S.mT)))},
      HasNearBounds c E r A κ δ → (∀ y, D y ⊆ polDomains S hj (levelPoint S j y)) →
      2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ →
      ∀ {ρ : ℝ}, 0 ≤ ρ → 2 * ρ ≤ δ → 2 * ρ * (S.L : ℝ) ^ S.mM ≤ 1 →
      ∀ {Y : Finset (Site (nn (hS S) S.mT S.k j))}, (∀ y, y ∉ Y → D y = ∅) →
      ∀ {p : Site (nn (hS S) S.mT S.k j)},
        (∀ y ∈ Y, dist (levelPoint S j y) (levelPoint S j p) / sp S.L S.k j ≤ (S.L : ℝ) ^ S.mM) →
      ∃ P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
        (∀ B₁ B₂, partialForm S c E D B₁ B₂ =
          ∑ b, ∑ b', P b b' *
            trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))) ∧
        IsDecayingCoeff P p (C * Y.card * A) ρ :=
  HasNearBounds.exists_isDecayingCoeff hG hGc hsimple

/-! ### The kernel -/

/-- **The kernel of a coefficient matrix about the site `p`**: `K_{μν}(x, y)` is the coefficient
of the bonds `⟨x + p, x + p + e_μ⟩` and `⟨y + p, y + p + e_ν⟩` of `T^{(j)}`. -/
def partialKernel (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ)
    (p : Site (nn (hS S) S.mT S.k j)) (μ ν : Fin 4) (x y : Fin 4 → ZMod (nn (hS S) S.mT S.k j)) :
    ℂ :=
  P (zoneBond S Q hj (x + p) μ) (zoneBond S Q hj (y + p) ν)

variable (S Q hj) in
/-- **The permutation of the bonds of `T^{(j)}` by a permutation of the coordinates about the site
`p`**: `⟨x + p, x + p + e_μ⟩ ↦ ⟨P x + p, P x + p + e_{σμ}⟩`, `(P x)_{σμ} = x_μ` (Core
`lem:cell-energy`, the proof, (Perm)). -/
def bondPermAbout (σ : Equiv.Perm (Fin 4)) (p : Site (nn (hS S) S.mT S.k j)) :
    LBond (zoneT S Q univ j hj) ≃ LBond (zoneT S Q univ j hj) :=
  (zoneBondEquiv S Q hj).symm.trans <| (σ.prodCongr <|
    (Equiv.subRight p).trans <| (σ.arrowCongr (Equiv.refl _)).trans (Equiv.addRight p)).trans
      (zoneBondEquiv S Q hj)

theorem bondPermAbout_zoneBond (σ : Equiv.Perm (Fin 4)) (p x : Site (nn (hS S) S.mT S.k j))
    (μ : Fin 4) :
    bondPermAbout S Q hj σ p (zoneBond S Q hj (x + p) μ) =
      zoneBond S Q hj (x ∘ σ.symm + p) (σ μ) := by
  have h : (zoneBondEquiv S Q hj).symm (zoneBond S Q hj (x + p) μ) = (μ, x + p) := by
    rw [Equiv.symm_apply_eq, zoneBondEquiv_apply]
  simp only [bondPermAbout, Equiv.trans_apply, h, zoneBondEquiv_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.subRight_apply, add_sub_cancel_right, Equiv.coe_addRight]
  rfl

/-- **The kernel of a cell** (Core `lem:cell-energy`, the proof, "The kernel of the cell"): the
kernel about `p` of a coefficient matrix has the properties (W), (S), (Dec) if the coefficients
decay from `p`, and (Perm) if they are invariant under the permutations of the coordinates about
`p`.  For the coefficients of a form this is the invariance of the form
(`HasNearBounds.coeff_imageBond`); for a form invariant under the permutations,
`IsDecayingCoeff.isCellKernel`. -/
theorem IsDecayingCoeff.isCellKernel_of_perm
    {P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    {p : Site (nn (hS S) S.mT S.k j)} {C ρ : ℝ} (h : IsDecayingCoeff P p C ρ) (hC : 0 ≤ C)
    (hρ : 0 ≤ ρ) (hperm : ∀ (σ : Equiv.Perm (Fin 4)) b b',
      P (bondPermAbout S Q hj σ p b) (bondPermAbout S Q hj σ p b') = P b b') :
    IsCellKernel (partialKernel P p) C ρ where
  ward ν y lam := by
    have := h.ward (fun z ↦ (lam (crd S j (S.ef z) - p) : ℂ)) (zoneBond S Q hj (y + p) ν)
    rw [← (zoneBond_bijective S Q hj).sum_comp, Fintype.sum_prod_type] at this
    simp only [crd_bondMinus, crd_bondPlus] at this
    rw [← this]
    refine Fintype.sum_equiv (Equiv.addRight p) _ _ fun x ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [partialKernel, Complex.real_smul, mul_comm, Equiv.coe_addRight, add_sub_cancel_right,
      add_right_comm, add_sub_cancel_right, Complex.ofReal_sub]
    rfl
  symm μ ν x y := h.symm _ _
  perm σ μ ν x y := by
    have := hperm σ (zoneBond S Q hj (x + p) μ) (zoneBond S Q hj (y + p) ν)
    rwa [bondPermAbout_zoneBond, bondPermAbout_zoneBond] at this
  norm_le μ ν x y i k := by
    have hd : ∀ (x : Fin 4 → ZMod (nn (hS S) S.mT S.k j)) (μ i : Fin 4), |(nc x i : ℝ)| ≤
        dist (levelPoint S j p) (zoneBond S Q hj (x + p) μ).val.2.1 / sp S.L S.k j :=
      fun x μ i ↦ by
      have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
      change _ ≤ dist (levelPoint S j p) (levelPoint S j (x + p)) / _
      rw [RetainedUnit.dist_levelPoint S hj, mul_div_cancel_right₀ _ hsp.ne']
      refine (Cover.abs_nc_le_dinf x i).trans_eq ?_
      simp [Blocks.dinf]
    refine (h.norm_le _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
    have := mul_le_mul_of_nonneg_left (add_le_add (hd x μ i) (hd y ν k)) hρ
    linarith

/-- **The kernel of a cell** (Core `lem:cell-energy`, the proof, "The kernel of the cell"): the
kernel about `p` of the coefficients of a form has the properties (W), (S), (Dec) if they decay from
`p`, and (Perm) if the form is invariant under the permutations of the coordinates about `p`
(`IsDecayingCoeff.isCellKernel_of_perm` with `coeff_apply_equiv`). -/
theorem IsDecayingCoeff.isCellKernel
    {P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ}
    {p : Site (nn (hS S) S.mT S.k j)} {C ρ : ℝ} (h : IsDecayingCoeff P p C ρ) (hC : 0 ≤ C)
    (hρ : 0 ≤ ρ) {T : Matrix (Fin N) (Fin N) ℂ} (hT : T ∈ G.lieCSubmodule hG) (hT0 : T ≠ 0)
    {F : (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) →
      (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) → ℂ}
    (hF : ∀ B₁ B₂, F B₁ B₂ = ∑ b, ∑ b', P b b' *
      trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ)))
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) B₁ B₂,
      F (B₁ ∘ bondPermAbout S Q hj σ p) (B₂ ∘ bondPermAbout S Q hj σ p) = F B₁ B₂) :
    IsCellKernel (partialKernel P p) C ρ :=
  h.isCellKernel_of_perm hC hρ fun σ ↦ coeff_apply_equiv hT hT0 hF _ (hperm σ)

end WilsonLoop

end CoreLean
