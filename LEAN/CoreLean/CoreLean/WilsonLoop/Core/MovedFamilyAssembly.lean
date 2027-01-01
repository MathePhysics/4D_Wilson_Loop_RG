module

public import CoreLean.WilsonLoop.Core.MovedFamilyBase
public import CoreLean.WilsonLoop.Core.MovedFamilyForms
public import CoreLean.WilsonLoop.Core.MovedFamilyHolo
public import CoreLean.WilsonLoop.Core.MovedFamilyInterface
public import CoreLean.WilsonLoop.Core.MovedFieldBounds
public import CoreLean.WilsonLoop.Core.PullFormsBounds
import CoreLean.CubeAsm2
import CoreLean.DT1
import CoreLean.FieldBoundsCongr
import CoreLean.LAFieldConfig
import CoreLean.LAIVDirect
import CoreLean.LAStepTop
import CoreLean.LR3
import CoreLean.P3B16
import CoreLean.WilsonLoop.Core.ChangeOfBaseForms
import CoreLean.WilsonLoop.Core.ExplicitCover
import CoreLean.WilsonLoop.Core.ExplicitStep
import CoreLean.WilsonLoop.Core.RegularRealPoints

/-!
# The moved pairs of a regular family at one point

The proof of Supplement `lem:moved-families` at one parameter: the moved pairs of a regular family
of the scale `n + 1` on `X`, moved by a form `B` on `X'⁺`, are representatives of the spaces of
the two runs at the scale `j` on `X' ⊆ X` (`def:regular-families`(ii)).

## Main statements

* `SpaceStabilityConstants.pairSpaceRep_restrictPair`: Core `prop:space-stability`(ii) for a
  pair `(W|_X, J|_X)` whose first entry agrees on `X` with that of the moved pair and whose second
  entry has the size `α₀`. Both runs of `lem:moved-families` use it: the second entries are never
  compared, only their sizes.
* `PairSpaceRep.restrict_half`: `lem:restriction` at a finer scale, into the halved constants
  which Core `prop:space-stability`(ii) asks for.
* `DivergenceFormsOn.mem_lieC`: a second entry has its values in `𝔤^c` at the interior bonds.
* `IsLocalShift.isInteriorBond_plusDomain`: the bonds of `X` are interior bonds of `X⁺`.

## References

Supplement `lem:moved-families`, `def:regular-families`, `lem:product-field`.
Core `prop:space-stability`, `def:pair-space`, `def:local-divergence-form`, `lem:restriction`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace RetainedSmallField

variable {S : SeqDom}

/-! ### Suprema of forms -/

section Suprema

variable [NeZero N] {X : Set (Tor (ellT S.L S.mT))}

/-- The value bound of a form on a smaller set at a lower scale, with the ratio of the units. -/
theorem sp_mul_sup1On_le_of_subset {X' : Set (Tor (ellT S.L S.mT))} (hX : X' ⊆ X) (i' i : ℕ)
    {Z : Form1 N (SequenceAverages.N0 S)} {a : ℝ} (h : sp S.L S.k i * sup1On S X Z ≤ a) :
    sp S.L S.k i' * sup1On S X' Z ≤ sp S.L S.k i' / sp S.L S.k i * a := by
  have h' := scaled_le (γ := a) 1 (Lattices.sp_pos (k := S.k) S.Lpos i')
    (Lattices.sp_pos (k := S.k) S.Lpos i)
    (supOn_nonneg fun _ ↦ norm_nonneg _) (sup1On_restrict S hX (A := Z) (A' := Z) fun _ _ _ ↦ rfl)
    (by rwa [pow_one])
  rwa [pow_one, pow_one] at h'

/-- The gradient bound of a form on a smaller set at a lower scale, with the square of the ratio
of the units. -/
theorem sp_sq_mul_supGradOn_le_of_subset {X' : Set (Tor (ellT S.L S.mT))} (hX : X' ⊆ X)
    (i' i : ℕ) {U : Config N (SequenceAverages.N0 S)} {Z : Form1 N (SequenceAverages.N0 S)}
    {a : ℝ} (h : sp S.L S.k i ^ 2 * supGradOn S X U Z ≤ a) :
    sp S.L S.k i' ^ 2 * supGradOn S X' U Z ≤ (sp S.L S.k i' / sp S.L S.k i) ^ 2 * a :=
  scaled_le 2 (Lattices.sp_pos (k := S.k) S.Lpos i') (Lattices.sp_pos (k := S.k) S.Lpos i)
    (supOn_nonneg fun _ ↦ norm_nonneg _)
    (supGradOn_restrict S hX (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl) h

end Suprema

/-! ### Restricted pairs and their moves -/

section Restricted

variable {X : Set (Tor (ellT S.L S.mT))}

/-- The restriction of a form to `X` reads it on the bonds of `X` only. -/
theorem restrictForm_congr {J J' : Form1 N (SequenceAverages.N0 S)}
    (h : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, J μ x = J' μ x) :
    restrictForm S X J = restrictForm S X J' :=
  funext fun b ↦ h _ _ b.2

variable [NeZero N]

omit [NeZero N] in
/-- **The first entry of the moved pair** of the restriction of `(V, J)` to `X` is the restriction
of `e^{ia₀Ã}V` (Core `eq:moved-pair`). -/
theorem movedPair_restrictPair_fst (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    (J Ã : Form1 N (SequenceAverages.N0 S)) (ψ' : Form0 N (SequenceAverages.N0 S)) :
    (movedPair S hG (restrictPair S X V J) Ã ψ').1 =
      restrictSupport S (fineSet S X) (expMul (aC S) Ã V) := by
  refine (restrictSupport_congr fun μ x hx ↦ ?_ :
    restrictSupport S (fineSet S X) (MovedPlaquette.move (pairConfig S (restrictPair S X V J)) Ã
      (a0 S)) = _)
  change expU (Complex.I • (((a0 S : ℝ) : ℂ) • Ã μ x)) *
    supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) V) μ x = _
  rw [support_config_value_on S _ V μ x hx, smul_smul]
  rfl

omit [NeZero N] in
/-- **The form of the representative of the moved pair** of a restricted form is the restriction
of the moved form `a₀⁻¹Ψ(a₀Ã, a₀J)` (Core `prop:space-stability`). -/
theorem movedRepForm_restrictForm (J Ã : Form1 N (SequenceAverages.N0 S)) :
    movedRepForm S (restrictForm S X J) Ã =
      restrictForm S X (RetainedSmallField.movedForm S Ã J) := by
  funext b
  simp only [movedRepForm, restrictForm, RetainedSmallField.movedForm, formValue_on S _ b.2]

end Restricted

/-! ### The second entries -/

variable [NeZero N] {hG : G.LieInput}

/-- **A second entry has its values in `𝔤^c` at the interior bonds** of `X`, for a gauge field
on the bonds of `X` (Core `def:local-divergence-form`: `𝐉 = D^*_UK + D_Uψ + p` there). -/
theorem DivergenceFormsOn.mem_lieC {βd : ℝ} {X : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {j : ℕ} {γ : ℝ} {J : Form1 N (SequenceAverages.N0 S)}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
    {p : Form1 N (SequenceAverages.N0 S)} (h : DivergenceFormsOn S hG βd X U j γ J K ψ p)
    (hU : ∀ ν, ∀ y ∈ bondsOf (fineSet S X) ν, U ν y ∈ G.carrier) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hI : IsInteriorBond S (fineSet S X) μ x) :
    J μ x ∈ G.lieC := by
  let V := supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U)
  have hV : ∀ ν y, V ν y ∈ G.carrier :=
    supportedConfigValue_mem_G (U := restrictSupport S (fineSet S X) U) fun b ↦ hU _ _ b.2
  have eV : ∀ ν, ∀ y ∈ bondsOf (fineSet S X) ν, V ν y = U ν y :=
    fun _ _ hy ↦ configValue_on S (restrictSupport S (fineSet S X) U) hy
  obtain ⟨eK, eψ⟩ := Ds2_D0_interior S eV hI K ψ
  have hK (ν : Fin 4) (hν : ν ≠ μ) : K ν μ x ∈ G.lieC ∧ K ν μ (x - unit _ ν) ∈ G.lieC := by
    obtain ⟨h₁, h₂⟩ := hI.2 ν hν
    rw [h.K_skew μ ν x hν.symm h₁, h.K_skew μ ν _ hν.symm h₂]
    exact ⟨(G.lieCSubmodule hG).neg_mem (h.K_mem μ ν x hν.symm h₁),
      (G.lieCSubmodule hG).neg_mem (h.K_mem μ ν _ hν.symm h₂)⟩
  rw [h.eq μ x hI, ← eK, ← eψ]
  exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem
    (Ds2_mem_lieC hG (fun ν ↦ hV ν _) hK)
    (D0_mem_lieC hG (hV μ x) (h.ψ_mem x hI.1.1) (h.ψ_mem _ hI.1.2))) (h.p_mem μ x hI)

/-- **Forms of a second entry and of an increment are forms of the sum**, with the sum of the
sizes (`DivergenceFormsOn.add`, with the increments written as differences). -/
theorem DivergenceFormsOn.of_sub {βd : ℝ} {X : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {j : ℕ} {γ γ' : ℝ}
    {J J' : Form1 N (SequenceAverages.N0 S)} {K K' : Form2 N (SequenceAverages.N0 S)}
    {ψ ψ' : Form0 N (SequenceAverages.N0 S)} {p p' : Form1 N (SequenceAverages.N0 S)}
    (h : DivergenceFormsOn S hG βd X U j γ J K ψ p)
    (h' : DivergenceFormsOn S hG βd X U j γ' (J' - J) (K' - K) (ψ' - ψ) (p' - p)) :
    DivergenceFormsOn S hG βd X U j (γ + γ') J' K' ψ' p' := by
  simpa only [add_sub_cancel] using h.add h'

/-- The second entry with forms on `Y ⊇ X` is of the same size on `X`, read with the restricted
gauge field and as a form on the bonds of `X`. -/
theorem DivergenceFormsOn.isOfSize_restrict {βd : ℝ} (hβ : 0 ≤ βd)
    {X Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) {U : Config N (SequenceAverages.N0 S)} {j : ℕ}
    (hjk : j ≤ S.k) {γ : ℝ} (hγ : 0 ≤ γ) {J : Form1 N (SequenceAverages.N0 S)}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
    {p : Form1 N (SequenceAverages.N0 S)} (h : DivergenceFormsOn S hG βd Y U j γ J K ψ p) :
    IsOfSize S hG βd X (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U))
      j γ (formValue S X (restrictForm S X J)) := by
  have hs := RetainedSmallField.isOfSize_restrict S hG hβ hXY le_rfl hjk
    (fun μ x hx ↦ configValue_on S (restrictSupport S (fineSet S X) U) hx)
    (fun μ x hx ↦ formValue_on S (restrictForm S X J) hx) ⟨hγ, K, ψ, p, h⟩
  rwa [div_self (Lattices.sp_pos S.Lpos j).ne', one_pow, one_mul] at hs

/-! ### Representatives -/

variable {Q : PairSetting hG S}

/-- **`lem:restriction` at a finer scale into the halved constants**: the restriction of a
representative of `𝔘^c_{j'}(Y; α'₀, α'₁)` to `X ⊆ Y` is a representative of
`𝔘^c_j(X; α₀/2, α₁/2)` when `6λα'₀ ≤ α₀` and `2λα'₁ ≤ α₁`, `λ = a_j/a_{j'}`. -/
theorem PairSpaceRep.restrict_half {X Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y) {j j' : ℕ}
    (hjj : j < j') (hj'k : j' ≤ S.k) (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) j') Y)
    {α₀ α₁ α₀' α₁' : ℝ} (hα₀' : 0 ≤ α₀')
    (h₀ : 6 * (sp S.L S.k j / sp S.L S.k j') * α₀' ≤ α₀)
    (h₁ : 2 * (sp S.L S.k j / sp S.L S.k j') * α₁' ≤ α₁)
    {V V₀ : Config N (SequenceAverages.N0 S)} {J A₀ : Form1 N (SequenceAverages.N0 S)}
    (h : PairSpaceRep Q j' Y α₀' α₁' α₀' (restrictPair S Y V J)
      (restrictSupport S (fineSet S Y) V₀) (restrictForm S Y A₀)) :
    PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) (restrictPair S X V J)
      (restrictSupport S (fineSet S X) V₀) (restrictForm S X A₀) := by
  have hr₀ : 0 ≤ sp S.L S.k j / sp S.L S.k j' :=
    (div_pos (Lattices.sp_pos S.Lpos j) (Lattices.sp_pos S.Lpos j')).le
  have hr₁ : sp S.L S.k j / sp S.L S.k j' ≤ 1 :=
    (div_le_one (Lattices.sp_pos S.Lpos j')).2 (S.sp_mono hjj.le)
  have hr := h.restrict_finer hXY hjj hj'k hY hα₀'
  rw [restrictPairTo_restrictPair hXY, restrictRealTo_restrictSupport hXY,
    restrictFormTo_restrictForm hXY] at hr
  refine hr.mono (by linarith only [h₀]) (by linarith only [h₁]) ?_
  have := mul_le_mul_of_nonneg_right (sq_le hr₀ hr₁) hα₀'
  nlinarith only [h₀, this, mul_nonneg hr₀ hα₀']

/-- `4(L^j + 2) < N₀`: the pairs of the Hölder numbers at the scales `j ≤ k` do not wrap around
the torus, for `L ≥ 7` (`WilsonLoop.Scales.four_mul_pow_add_two_lt_size` for the scales of `S`). -/
theorem four_mul_pow_add_two_lt_N0 (S : SeqDom) {j : ℕ} (hjk : j ≤ S.k) (hL : 7 ≤ S.L) :
    4 * (S.L ^ j + 2) < SequenceAverages.N0 S := by
  rw [N0_eq S]
  exact WilsonLoop.Scales.four_mul_pow_add_two_lt_size
    ⟨S.L, S.L_odd, S.three_le_L, S.k, S.mT, S.one_le_mT⟩ hL hjk

end RetainedSmallField

namespace WilsonLoop

variable [NeZero N] {hG : G.LieInput} {R : SeqDom} {P : DerivedConstants hG R.L} {a₆ c₁₅ : ℝ}

/-- **Core `prop:space-stability`(ii) for restricted pairs**: let `(V|_X, J|_X)` be a
representative of `𝔘^c_j(X; α₀/2, α₁/2)` with the real part `V₀` and the form `A₀`, and let
`Ã` be a form with values in `𝔤^c` whose three numbers on `X` are at most `ρ ≤ c₁₅ min{α₀, α₁}`.
A pair `(W|_X, J'|_X)` whose first entry is that of the moved pair, `W = e^{ia₀Ã}V` on the bonds
of `X`, and whose second entry has its values in `𝔤^c` and the size `α₀` is a representative of
`𝔘^c_j(X; α₀, α₁)` with the real part `V₀` and a form `A''` with `A'' = a₀⁻¹Ψ(a₀Ã, a₀A₀)` on the
bonds of `X`. The second entries are compared only through their sizes. -/
theorem SpaceStabilityConstants.pairSpaceRep_restrictPair
    (hS : SpaceStabilityConstants hG R P a₆ c₁₅) {S : SeqDom} {Q : PairSetting hG S}
    (hL : S.L = R.L) (hP : Q.P.SameNumbers P) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hm : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {j : ℕ} (hjk : j ≤ S.k)
    (hN : 4 * (S.L ^ j + 2) < SequenceAverages.N0 S) {X : Set (Tor (ellT S.L S.mT))}
    {α₀ α₁ : ℝ} (hα₀ : α₀ ∈ Icc 0 a₆) (hα₁ : α₁ ∈ Icc 0 a₆)
    {V V₀ : Config N (SequenceAverages.N0 S)} {J A₀ : Form1 N (SequenceAverages.N0 S)}
    (hq : PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) (restrictPair S X V J)
      (restrictSupport S (fineSet S X) V₀) (restrictForm S X A₀))
    {Ã : Form1 N (SequenceAverages.N0 S)} (hÃm : ∀ μ x, Ã μ x ∈ G.lieC) {ρ : ℝ}
    (hρ : ρ ≤ c₁₅ * min α₀ α₁) (hÃ : FieldBounds S X j V₀ Q.βd ρ Ã)
    {W : Config N (SequenceAverages.N0 S)} {J' A'' : Form1 N (SequenceAverages.N0 S)}
    (hW : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, W μ x = expMul (aC S) Ã V μ x)
    (hA'' : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, RetainedSmallField.movedForm S Ã A₀ μ x = A'' μ x)
    (hJ' : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, J' μ x ∈ G.lieC)
    (hsize : IsOfSize S hG Q.βd X
      (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) V₀)) j α₀
      (formValue S X (restrictForm S X J'))) :
    PairSpaceRep Q j X α₀ α₁ α₀ (restrictPair S X W J') (restrictSupport S (fineSet S X) V₀)
      (restrictForm S X A'') := by
  have hÃ' := hÃ.congr_config hN fun μ x hx ↦
    (configValue_on S (restrictSupport S (fineSet S X) V₀) hx).symm
  have hρ₀ : 0 ≤ ρ :=
    (mul_nonneg (Lattices.sp_pos S.Lpos j).le (supOn_nonneg fun _ ↦ norm_nonneg _)).trans hÃ.sup
  have hz := BaseForms.divergenceFormsOn_zero (hG := hG) Q.βd X
    (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) V₀)) j hρ₀
  obtain ⟨hrep, -⟩ := hS.2.2 S Q hL hP hϱ hm hjk hα₀.1 hα₁.1 hα₀.2 hα₁.2 hq Ã hÃm 0
    (fun _ ↦ (G.lieCSubmodule hG).zero_mem) hρ hÃ'.sup hÃ'.grad hÃ'.holder hz.ψ_sup hz.ψ_holder
  rw [movedRepForm_restrictForm, restrictForm_congr hA''] at hrep
  exact hrep.withSecond
    ((restrictSupport_congr hW).trans (movedPair_restrictPair_fst hG V J Ã 0).symm)
    (fun b ↦ hJ' _ _ b.2) hsize

end WilsonLoop

namespace Lattices.SeqDom.IsLocalShift

open RetainedSmallField

/-- The bonds of run B on a set of the torus of run A are finitely many. The instance of
`RetainedRegularTerms` for `XBonds S X` is not found at `S = s.fine`, so the pairs of run B on
`X'⁺` in Supplement `lem:moved-families` read this one; both are `Fintype.ofFinite`. It is scoped,
so that statements elaborated elsewhere under `open Classical` keep their instance. -/
noncomputable scoped instance fintypeXBondsFine {A : SeqDom} (s : A.IsLocalShift)
    (X : Set (Tor (ellT A.L A.mT))) : Fintype (XBonds s.fine X) :=
  Fintype.ofFinite _

variable [NeZero N] {hG : G.LieInput} {A : SeqDom} {s : A.IsLocalShift}
  {QA : PairSetting hG A} {QB : PairSetting hG s.fine}

omit [NeZero N] in
/-- **The bonds of `X` are interior bonds of `X⁺`** (Supplement `def:regular-families`): the
sites of the plaquettes at a bond of `X` are within `a_{-1} ≤ 6a₀` of its ends. -/
theorem isInteriorBond_plusDomain (s : A.IsLocalShift) {X : Set (Tor (ellT A.L A.mT))}
    {μ : Fin 4} {x : Site (SequenceAverages.N0 s.fine)} (hx : x ∈ bondsOf (fineSet s.fine X) μ) :
    IsInteriorBond s.fine (fineSet s.fine (plusDomain A X)) μ x := by
  have ha : a0 s.fine ≤ 6 * a0 A := by
    rw [← L_mul_a0_fine (s := s)]
    have : (1 : ℝ) ≤ A.L := by exact_mod_cast A.Lpos
    nlinarith [a0_pos s.fine]
  have near {y : Site (SequenceAverages.N0 s.fine)} (hy : s.fine.ef y ∈ X)
      (z : Site (SequenceAverages.N0 s.fine)) (hz : dist (s.fine.ef z) (s.fine.ef y) ≤ a0 s.fine) :
      s.fine.ef z ∈ plusDomain A X :=
    mem_cthickening_of_dist_le _ _ _ _ hy (hz.trans ha)
  have hsix := six_of_near s.fine (subset_plusDomain A X hx.1) (subset_plusDomain A X hx.2)
    (near hx.1) (near hx.2)
  exact ⟨⟨subset_plusDomain A X hx.1, subset_plusDomain A X hx.2⟩,
    fun ν hν ↦ ⟨plaqIn_swap (hsix ν hν).1, plaqIn_swap (hsix ν hν).2⟩⟩


variable {R : SeqDom} {P : DerivedConstants hG R.L} {a₆ c₁₅ C c : ℝ}
  {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)}
  {n j : ℕ} {X X' : Set (Tor (ellT A.L A.mT))} {α₀ α₁ αr α₀' α₁' ρ : ℝ}
  {U : Config N (SequenceAverages.N0 s.fine)} {F : ℂ → BaseForms N s.fine}

/-- The scale `a_j` of run A is the index `j + 1` of run B (`sp_shift` as read by `s.fine`, for
rewriting). -/
theorem sp_fine_succ (s : A.IsLocalShift) (j : ℕ) :
    sp s.fine.L s.fine.k (j + 1) = sp A.L A.k j :=
  sp_shift A j

omit [NeZero N] in
/-- The bonds of `X'⁺` are bonds of `X⁺` for `X' ⊆ X`. -/
theorem bondsOf_plusDomain_mono (hXX : X' ⊆ X) {μ : Fin 4} {x : Site (SequenceAverages.N0 s.fine)}
    (hx : x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ) :
    x ∈ bondsOf (fineSet s.fine (plusDomain A X)) μ :=
  have hp := preimage_mono (f := s.fine.ef) (cthickening_subset_of_subset (6 * a0 A) hXX)
  ⟨hp hx.1, hp hx.2⟩

/-- **Run B at one point** (Supplement `lem:moved-families`, the moved pairs of run B): let `F'`
be forms whose configuration is `e^{ia_{-1}B}` times that of `F z` on the bonds of `X'`, and
whose second entry has forms of the size `α₀` on `X'⁺`. Then the restriction of the pair of `F'`
to `X'` is a representative of `𝔘^{c,B}_j(X'; α₀, α₁)` with the real part `U` and the form
`A'' = a_{-1}⁻¹Ψ(a_{-1}B, a_{-1}A')`, by Core `prop:space-stability`(ii) with `ψ' = 0` at the
restriction of the representative of the family to `X'`. -/
theorem IsRegularFamily.rep_of_cfg_eq (hS : SpaceStabilityConstants hG R P a₆ c₁₅)
    (hAL : A.L = R.L) (hPB : QB.P.SameNumbers P) (hϱB : QB.P.ϱ ≤ QB.layer.ϱb)
    (hmB : 2 * (27 + A.L) * A.L ^ QB.mc ≤ A.L ^ A.mM)
    (h : s.IsRegularFamily QA QB Lt (n + 1) X α₀' α₁' αr U F) (hX : IsLocDomain A (n + 1) X)
    (hXX : X' ⊆ X) (hjn : j ≤ n) (hnk : n + 1 ≤ A.k) (hL : 7 ≤ A.L)
    (hα₀ : α₀ ∈ Icc 0 a₆) (hα₁ : α₁ ∈ Icc 0 a₆) (hα₀' : 0 ≤ α₀')
    (h₀ : 6 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₀' ≤ α₀)
    (h₁ : 2 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₁' ≤ α₁)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 4) {B : Form1 N (SequenceAverages.N0 s.fine)}
    (hBm : ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ, B μ x ∈ G.lieC)
    (hρ : ρ ≤ c₁₅ * min α₀ α₁) (hB : FieldBounds s.fine (plusDomain A X') (j + 1) U QB.βd ρ B)
    {F' : BaseForms N s.fine}
    (hcfg : ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine X') μ,
      F'.cfg U μ x = expMul (aC s.fine) B ((F z).cfg U) μ x)
    (hA : ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine X') μ,
      RetainedSmallField.movedForm s.fine B (F z).A μ x = F'.A μ x)
    (hD : DivergenceFormsOn s.fine hG QB.βd (plusDomain A X') U (j + 1) α₀
      (F'.second U) F'.K F'.ψ F'.p) :
    PairSpaceRep QB (j + 1) X' α₀ α₁ α₀ (F'.pairOn X' U)
      (restrictSupport s.fine (fineSet s.fine X') U) (restrictForm s.fine X' F'.A) := by
  set B' := formValue s.fine X' (restrictForm s.fine X' B)
  have hX'p := subset_plusDomain A X'
  have hB' (μ : Fin 4) (x : Site (SequenceAverages.N0 s.fine))
      (hx : x ∈ bondsOf (fineSet s.fine X') μ) : B' μ x = B μ x :=
    formValue_on s.fine _ hx
  have hB'm (μ : Fin 4) (x : Site (SequenceAverages.N0 s.fine)) : B' μ x ∈ G.lieC := by
    by_cases hx : x ∈ bondsOf (fineSet s.fine X') μ
    · rw [hB' μ x hx]
      exact hBm μ x ⟨hX'p hx.1, hX'p hx.2⟩
    · rw [show B' μ x = 0 from dite_eq_right_of_eq_false (eq_false hx)]
      exact (G.lieCSubmodule hG).zero_mem
  have hjk : j + 1 ≤ s.fine.k := by rw [fine_k]; omega
  have hN := four_mul_pow_add_two_lt_N0 s.fine hjk hL
  have hr : sp s.fine.L s.fine.k (j + 1) / sp s.fine.L s.fine.k (n + 1 + 1) =
      sp A.L A.k j / sp A.L A.k (n + 1) := by
    rw [sp_fine_succ, sp_fine_succ]
  have hq := (h.rep z hz).restrict_half (S := s.fine) hXX (j := j + 1) (j' := n + 1 + 1)
    (by omega) (by rw [fine_k]; omega)
    (s.isCubeUnion_fine_of_isLocDomain hX) hα₀' (hr ▸ h₀) (hr ▸ h₁)
  have hU (ν : Fin 4) (y : Site (SequenceAverages.N0 s.fine))
      (hy : y ∈ bondsOf (fineSet s.fine (plusDomain A X')) ν) : U ν y ∈ G.carrier :=
    h.real_mem ν y (bondsOf_plusDomain_mono hXX hy)
  refine hS.pairSpaceRep_restrictPair (S := s.fine) hAL hPB hϱB hmB hjk hN hα₀ hα₁ hq hB'm hρ
    ((WilsonLoop.FieldBounds.restrict_set (S := s.fine) hX'p QB.βd_pos.le hB).congr (by omega)
      fun μ x hx ↦ (hB' μ x hx).symm)
    (fun μ x hx ↦ ?_) (fun μ x hx ↦ ?_)
    (fun μ x hx ↦ hD.mem_lieC hU (s.isInteriorBond_plusDomain hx))
    (hD.isOfSize_restrict (S := s.fine) QB.βd_pos.le hX'p hjk hα₀.1)
  · rw [hcfg μ x hx]
    simp only [expMul, hB' μ x hx]
  · rw [← hA μ x hx]
    simp only [RetainedSmallField.movedForm, hB' μ x hx]

/-- **Run A at one point** (Supplement `lem:moved-families`, the moved pairs of run A): let `F'`
be forms with `A'' ∈ 𝔤^c` on the bonds of `X'⁺` and small, whose image `Y'' = Y_U(A'')` differs
from `Y' = Y_U(A')` of `F z` by a field of the three numbers `ϱ`, and whose pulled-back second
entry has forms of the size `α₀` on `X'`. Then the restriction of the pull-back of `F'` to `X'`
is a representative of `𝔘^{c,A}_j(X'; α₀, α₁)` with the real part `M(U)` and the form `Y''`: its
first entry agrees on the bonds of `X'` with that of the moved pair of the restriction of the
pull-back of `F z` by the inverse product field `𝐀^P` (`lem:product-field`), with
`e^{ia₀𝐀^P}e^{ia₀Y'} = e^{ia₀Y''}`, and its second entry has the size `α₀` (Core
`prop:space-stability`(ii) with `ψ' = 0`, through
`SpaceStabilityConstants.pairSpaceRep_restrictPair`; the second entries are not compared). The
values in `𝔤^c` of `Y''` and of the second entry are taken from
`hV : RegularAverageValues G A.L c`. -/
theorem IsRegularFamily.pullBack_rep_of_forms (hS : SpaceStabilityConstants hG R P a₆ c₁₅)
    (hAL : A.L = R.L) (hPA : QA.P.SameNumbers P) (hϱA : QA.P.ϱ ≤ QA.layer.ϱb)
    (hmA : 2 * (27 + A.L) * A.L ^ QA.mc ≤ A.L ^ A.mM) (hV : RegularAverageValues G A.L c)
    (h : s.IsRegularFamily QA QB (s.torusLiftT U) (n + 1) X α₀' α₁' αr U F)
    (hX : IsLocDomain A (n + 1) X) (hset : IsRegularAverageSetting G s j X' U αr) (hαrc : αr ≤ c)
    (hXX : X' ⊆ X) (hjn : j ≤ n) (hnk : n + 1 ≤ A.k) (hL : 7 ≤ A.L)
    (hα₀ : α₀ ∈ Icc 0 a₆) (hα₁ : α₁ ∈ Icc 0 a₆) (hα₀' : 0 ≤ α₀')
    (h₀ : 6 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₀' ≤ α₀)
    (h₁ : 2 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₁' ≤ α₁) (hα₁s : 208 * α₁ ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 4) {F' : BaseForms N s.fine}
    (hFm : ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ, F'.A μ x ∈ G.lieC)
    (hFs : sp A.L A.k j * sup1On s.fine (plusDomain A X') F'.A +
      sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X') U F'.A ≤ c)
    {ϱ : ℝ} (hϱ : ϱ ≤ 1 / 16) (hϱc : 2 * ϱ ≤ c₁₅ * min α₀ α₁)
    (hY : FieldBounds A X' j (s.twoRunAverage U) QA.βd ϱ
      ((s.pullForms U (s.torusLiftT U) F').A - (s.pullForms U (s.torusLiftT U) (F z)).A))
    {β γ : ℝ} (hD : DivergenceFormsOn s.fine hG β (plusDomain A X') U (j + 1) γ
      (F'.second U) F'.K F'.ψ F'.p)
    (hDA : DivergenceFormsOn A hG QA.βd X' (s.twoRunAverage U) j α₀
      ((s.pullForms U (s.torusLiftT U) F').second (s.twoRunAverage U))
      (s.pullForms U (s.torusLiftT U) F').K (s.pullForms U (s.torusLiftT U) F').ψ
      (s.pullForms U (s.torusLiftT U) F').p) :
    PairSpaceRep QA j X' α₀ α₁ α₀
      ((s.pullForms U (s.torusLiftT U) F').pairOn X' (s.twoRunAverage U))
      (restrictSupport A (fineSet A X') (s.twoRunAverage U))
      (restrictForm A X' (s.pullForms U (s.torusLiftT U) F').A) := by
  set V := s.twoRunAverage U
  set Y' := (s.pullForms U (s.torusLiftT U) (F z)).A
  have hjk : j ≤ A.k := by omega
  have hsp := (Lattices.sp_pos (k := A.k) A.Lpos j).le
  have hq := (h.pullBack_rep z hz).restrict_half hXX (j := j) (by omega) hnk hX.isCubeUnion hα₀'
    h₀ h₁
  have hVG (μ : Fin 4) (x : Site (SequenceAverages.N0 A)) (hx : x ∈ bondsOf (fineSet A X') μ) :
      V μ x ∈ G.carrier :=
    hq.real_mem ⟨(μ, x), hx⟩
  have hY'1 : sp A.L A.k j * sup1On A X' Y' ≤ α₁ / 2 :=
    (mul_le_mul_of_nonneg_left (sup1On_restrict A subset_rfl
      fun μ x hx ↦ (formValue_on A (restrictForm A X' Y') hx).symm) hsp).trans hq.form_sup
  have hY'2 : sp A.L A.k j ^ 2 * supGradOn A X' V Y' ≤ α₁ / 2 :=
    (mul_le_mul_of_nonneg_left (supGradOn_restrict A subset_rfl
      (fun μ x hx ↦ (support_config_value_on A _ V μ x hx).symm)
      fun μ x hx ↦ (formValue_on A (restrictForm A X' Y') hx).symm) (sq_nonneg _)).trans
      hq.form_grad
  obtain ⟨AP, hAPm, -, hAP, hAPb⟩ := exists_movedForm_eq hG (Y' := Y')
    (Y'' := (s.pullForms U (s.torusLiftT U) F').A) hset.one_le hjk hVG
    ⟨QA.βd_pos.le, QA.βd_lt_one.le⟩ (fun μ x hx ↦ hq.form_mem ⟨(μ, x), hx⟩)
    ((hV s rfl hset hαrc).1 F'.A hFm hFs) hY'1 hY'2 (by linarith only [hα₁s]) hϱ hY
  refine hS.pairSpaceRep_restrictPair hAL hPA hϱA hmA hjk (four_mul_pow_add_two_lt_N0 A hjk hL)
    hα₀ hα₁ hq hAPm hϱc hAPb (fun μ x hx ↦ ?_) hAP (fun μ x hx ↦ ?_)
    (hDA.isOfSize_restrict QA.βd_pos.le subset_rfl hjk hα₀.1)
  · have e₁ : a0 A * ‖AP μ x‖ < 1 / 4 :=
      (a0_mul_norm_le_of_sup1On_le hAPb.sup hx).trans_lt (by linarith only [hϱ])
    have e₂ : a0 A * ‖Y' μ x‖ < 1 / 4 :=
      (a0_mul_norm_le_of_sup1On_le hY'1 hx).trans_lt (by linarith only [hα₁s])
    simp only [BaseForms.cfg, expMul]
    rw [← hAP μ x hx, RetainedSmallField.movedForm, expU_inv_smul_psi (a0_pos (S := A)) e₁ e₂,
      mul_assoc]
  · exact (hV s rfl hset hαrc).2 F'.K F'.ψ F'.p hD.K_mem hD.ψ_mem hD.p_mem μ x hx

end Lattices.SeqDom.IsLocalShift

end CoreLean
