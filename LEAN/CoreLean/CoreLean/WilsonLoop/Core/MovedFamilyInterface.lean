module

public import CoreLean.WilsonLoop.Core.MovedFamilies
public import CoreLean.LR5
import CoreLean.SS4e
import CoreLean.WilsonLoop.Core.Formations

/-!
# The Core interface of moved pairs

The operations on the data of Core `def:local-divergence-form` and `def:pair-space` that the
proof of Supplement `lem:moved-families` performs on a regular family (`def:regular-families`).

## Main statements

* `DivergenceFormsOn.add`: forms of two second entries add up to forms of their sum, with the
  sum of the sizes (the suprema and the Hölder numbers are subadditive: `sup2On_add_le`,
  `holder2On_add_le`, `sup0On_add_le`, `holder0On_add_le`, `supInteriorOn_add_le`).
* `DivergenceFormsOn.restrict_scale`: the forms on a smaller set at a lower scale, with the
  factor `a_{i'}/a_i` (as `IsOfSize.restrict_scale`, but for given forms).
* `DivergenceFormsOn.congr_interior`: the second entry is read at the interior bonds only.
* `PairSpaceRep.withSecond`: the conditions (i)–(iv) of `def:pair-space` read the second entry
  only through its values in `𝔤^c` and the condition (iii).
* `PairSpaceRep.restrict_finer`: `lem:restriction` at a finer scale, with the condition (iv),
  for a given representative.
* `PairSetting.withExponent`, `PairConditions.withExponent`: the conditions (i)–(iii) for
  another exponent `β_d`, as for the exponent `β_b` of the real points of a family.
* `restrictPairTo_restrictPair`, `restrictRealTo_restrictSupport`, `restrictFormTo_restrictForm`:
  restricting in two steps is restricting once.
* `IsLocalShift.isCubeUnion_fine_of_isLocDomain`: a domain of the scale `j` of run A is a union
  of cubes of the grid of the scale `j + 1` of run B.
* `IsLocalShift.IsRegularFamily.of_point`: a regular family from (i), holomorphy, (ii) at every
  point (`IsRegularPoint`) and (iii).

## References

Core `def:local-divergence-form`, `def:pair-space`, `lem:restriction`; Supplement
`def:two-local-sequences`, `def:regular-families`, `lem:moved-families`.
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

variable {S : SeqDom} {hG : G.LieInput}

/-! ### Subadditivity of the five numbers -/

section Subadditive

variable (X : Set (Tor (ellT S.L S.mT)))

/-- `‖K + K'‖_∞ ≤ ‖K‖_∞ + ‖K'‖_∞` over the plaquettes of `X`. -/
theorem sup2On_add_le (K K' : Form2 N (SequenceAverages.N0 S)) :
    sup2On S X (K + K') ≤ sup2On S X K + sup2On S X K' := by
  simpa only [sup2On, Pi.add_apply] using
    supOn_add_le (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) ↦
      q.1 ≠ q.2.1 ∧ PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
      (fun q ↦ K q.1 q.2.1 q.2.2) fun q ↦ K' q.1 q.2.1 q.2.2

/-- `‖ψ + ψ'‖_∞ ≤ ‖ψ‖_∞ + ‖ψ'‖_∞` over the sites of `X`. -/
theorem sup0On_add_le (ψ ψ' : Form0 N (SequenceAverages.N0 S)) :
    sup0On S X (ψ + ψ') ≤ sup0On S X ψ + sup0On S X ψ' := by
  simpa only [sup0On, Pi.add_apply] using
    supOn_add_le (P := fun x : Site (SequenceAverages.N0 S) ↦ x ∈ fineSet S X) ψ ψ'

/-- `‖p + p'‖_∞ ≤ ‖p‖_∞ + ‖p'‖_∞` over the interior bonds of `X`. -/
theorem supInteriorOn_add_le (p p' : Form1 N (SequenceAverages.N0 S)) :
    supInteriorOn S X (p + p') ≤ supInteriorOn S X p + supInteriorOn S X p' := by
  simpa only [supInteriorOn, Pi.add_apply] using
    supOn_add_le (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) ↦
      IsInteriorBond S (fineSet S X) q.1 q.2) (fun q ↦ p q.1 q.2) fun q ↦ p' q.1 q.2

/-- The Hölder number `‖K‖^{(j)}_{β,X}` of a `2`-form is subadditive. -/
theorem holder2On_add_le [NeZero N] (j : ℕ) (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (K K' : Form2 N (SequenceAverages.N0 S)) :
    holder2On S X j U β (K + K') ≤ holder2On S X j U β K + holder2On S X j U β K' := by
  exact holderNormOn_add_le (L := S.L) (j := j) (U := U) (β := β)
      (f := fun q : Fin 4 × Fin 4 ↦ K q.1 q.2) (g := fun q ↦ K' q.1 q.2)
      (P := fun q x x' ↦ q.1 ≠ q.2 ∧
        pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X)

/-- The Hölder number `‖ψ‖^{(j)}_{β,X}` of a `0`-form is subadditive. -/
theorem holder0On_add_le [NeZero N] (j : ℕ) (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (ψ ψ' : Form0 N (SequenceAverages.N0 S)) :
    holder0On S X j U β (ψ + ψ') ≤ holder0On S X j U β ψ + holder0On S X j U β ψ' := by
  exact holderNormOn_add_le (L := S.L) (j := j) (U := U) (β := β)
      (f := fun _ : Unit ↦ ψ) (g := fun _ ↦ ψ')
      (P := fun _ x x' ↦ pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X)

end Subadditive

/-! ### The forms of a second entry -/

section DivergenceForms

variable [NeZero N]

/-- **Forms of two second entries add up**, with the sum of the sizes
(Core `def:local-divergence-form`; `D^*_U` and `D_U` are additive). -/
theorem DivergenceFormsOn.add {βd : ℝ} {X : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {j : ℕ} {γ γ' : ℝ}
    {J J' : Form1 N (SequenceAverages.N0 S)} {K K' : Form2 N (SequenceAverages.N0 S)}
    {ψ ψ' : Form0 N (SequenceAverages.N0 S)} {p p' : Form1 N (SequenceAverages.N0 S)}
    (h : DivergenceFormsOn S hG βd X U j γ J K ψ p)
    (h' : DivergenceFormsOn S hG βd X U j γ' J' K' ψ' p') :
    DivergenceFormsOn S hG βd X U j (γ + γ') (J + J') (K + K') (ψ + ψ') (p + p') := by
  have hsp := (Lattices.sp_pos (k := S.k) S.Lpos j).le
  have size {k : ℕ} {x a b : ℝ} (hx : x ≤ a + b) (ha : sp S.L S.k j ^ k * a ≤ γ)
      (hb : sp S.L S.k j ^ k * b ≤ γ') : sp S.L S.k j ^ k * x ≤ γ + γ' :=
    (mul_le_mul_of_nonneg_left hx (pow_nonneg hsp k)).trans
      (by rw [mul_add]; exact add_le_add ha hb)
  exact
    { K_mem := fun μ ν x hne hP ↦
        (G.lieCSubmodule hG).add_mem (h.K_mem μ ν x hne hP) (h'.K_mem μ ν x hne hP)
      ψ_mem := fun x hx ↦ (G.lieCSubmodule hG).add_mem (h.ψ_mem x hx) (h'.ψ_mem x hx)
      p_mem := fun μ x hI ↦ (G.lieCSubmodule hG).add_mem (h.p_mem μ x hI) (h'.p_mem μ x hI)
      eq := fun μ x hI ↦ by
        simp only [Pi.add_apply, WilsonLoop.Ds2_add, WilsonLoop.D0_add]
        rw [h.eq μ x hI, h'.eq μ x hI]
        abel
      K_sup := size (sup2On_add_le X K K') h.K_sup h'.K_sup
      K_holder := size (holder2On_add_le X j U βd K K') h.K_holder h'.K_holder
      ψ_sup := size (sup0On_add_le X ψ ψ') h.ψ_sup h'.ψ_sup
      ψ_holder := size (holder0On_add_le X j U βd ψ ψ') h.ψ_holder h'.ψ_holder
      p_sup := size (supInteriorOn_add_le X p p') h.p_sup h'.p_sup
      K_skew := fun μ ν x hne hP ↦ by
        simp only [Pi.add_apply, h.K_skew μ ν x hne hP, h'.K_skew μ ν x hne hP, neg_add] }

/-- **The forms of a second entry on a smaller set and for a lower scale**, with the factor
`a_{i'}/a_i` (Core `def:local-divergence-form`). -/
theorem DivergenceFormsOn.restrict_scale {βd : ℝ} (hβ : 0 ≤ βd) {X' X : Set (Tor (ellT S.L S.mT))}
    (hX : X' ⊆ X) {U : Config N (SequenceAverages.N0 S)} {i' i : ℕ} (hi : i' ≤ i) {γ γ' : ℝ}
    (hγ : sp S.L S.k i' / sp S.L S.k i * γ ≤ γ') {J : Form1 N (SequenceAverages.N0 S)}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
    {p : Form1 N (SequenceAverages.N0 S)} (h : DivergenceFormsOn S hG βd X U i γ J K ψ p) :
    DivergenceFormsOn S hG βd X' U i' γ' J K ψ p := by
  have hq := (div_pos (Lattices.sp_pos (k := S.k) S.Lpos i')
    (Lattices.sp_pos (k := S.k) S.Lpos i)).le
  have hfin : fineSet S X' ⊆ fineSet S X := preimage_mono hX
  have hpl {μ ν x} (hP : PlaqIn (fineSet S X') μ ν x) : PlaqIn (fineSet S X) μ ν x :=
    ⟨hfin hP.1, hfin hP.2.1, hfin hP.2.2.1, hfin hP.2.2.2⟩
  have hin {μ x} (hI : IsInteriorBond S (fineSet S X') μ x) :
      IsInteriorBond S (fineSet S X) μ x :=
    ⟨⟨hfin hI.1.1, hfin hI.1.2⟩, fun ν hν ↦ ⟨hpl (hI.2 ν hν).1, hpl (hI.2 ν hν).2⟩⟩
  have size {k : ℕ} (hk : 1 ≤ k) {T' T : ℝ} (hT : 0 ≤ T) (hTT : T' ≤ T)
      (hb : sp S.L S.k i ^ k * T ≤ γ) : sp S.L S.k i' ^ k * T' ≤ γ' :=
    (unit_lower hi hk hT hTT).trans ((mul_le_mul_of_nonneg_left hb hq).trans hγ)
  have hsup {α : Type} [Finite α] {P P' : α → Prop} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
      (hP : ∀ a, P' a → P a) : 0 ≤ supOn P f ∧ supOn P' f ≤ supOn P f :=
    ⟨supOn_nonneg hf, supOn_mono hf hP⟩
  exact
    { K_mem := fun μ ν x hne hP ↦ h.K_mem μ ν x hne (hpl hP)
      ψ_mem := fun x hx ↦ h.ψ_mem x (hfin hx)
      p_mem := fun μ x hI ↦ h.p_mem μ x (hin hI)
      eq := fun μ x hI ↦ h.eq μ x (hin hI)
      K_sup := have hs := hsup (fun _ ↦ norm_nonneg _) fun _ ha ↦ ⟨ha.1, hpl ha.2⟩
        size (by norm_num) hs.1 hs.2 h.K_sup
      K_holder := size (by norm_num) holderNormOn_nonneg
        (holderNormOn_mono S.Lpos hi hβ fun _ _ _ _ hb _ _ _ ↦ ⟨⟨hb.1, hb.2.trans hX⟩, rfl⟩)
        h.K_holder
      ψ_sup := have hs := hsup (fun _ ↦ norm_nonneg _) fun _ ha ↦ hfin ha
        size (by norm_num) hs.1 hs.2 h.ψ_sup
      ψ_holder := size (by norm_num) holderNormOn_nonneg
        (holderNormOn_mono S.Lpos hi hβ fun _ _ _ _ hb _ _ _ ↦ ⟨hb.trans hX, rfl⟩) h.ψ_holder
      p_sup := have hs := hsup (fun _ ↦ norm_nonneg _) fun _ ha ↦ hin ha
        size (by norm_num) hs.1 hs.2 h.p_sup
      K_skew := fun μ ν x hne hP ↦ h.K_skew μ ν x hne (hpl hP) }

omit [NeZero N] in
/-- The second entry is read at the interior bonds only (Core `def:local-divergence-form`). -/
theorem DivergenceFormsOn.congr_interior {βd : ℝ} {X : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {j : ℕ} {γ : ℝ} {J J' : Form1 N (SequenceAverages.N0 S)}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
    {p : Form1 N (SequenceAverages.N0 S)}
    (hJ : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → J' μ x = J μ x)
    (h : DivergenceFormsOn S hG βd X U j γ J K ψ p) : DivergenceFormsOn S hG βd X U j γ J' K ψ p :=
  { h with eq := fun μ x hI ↦ (hJ μ x hI).trans (h.eq μ x hI) }

end DivergenceForms

/-! ### Representatives of pairs -/

section Representatives

variable [NeZero N] {Q : PairSetting hG S} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))}

/-- **The conditions (i)–(iv) read the second entry only through (iii) and its values in
`𝔤^c`** (Core `def:pair-space`): a pair with the same first entry and a second entry of the
size `γ₀'` has the same representative. -/
theorem PairSpaceRep.withSecond {α₀ α₁ γ₀ γ₀' : ℝ} {q q' : PairOn (N := N) S X}
    {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat}
    (h : PairSpaceRep Q j X α₀ α₁ γ₀ q U A') (h₁ : q'.1 = q.1) (hmem : ∀ b, q'.2 b ∈ G.lieC)
    (hsize : IsOfSize S hG Q.βd X (supportedConfigValue S (fineSet S X) U) j γ₀'
      (formValue S X q'.2)) :
    PairSpaceRep Q j X α₀ α₁ γ₀' q' U A' := by
  have hc : pairConfig S q' = pairConfig S q := by rw [pairConfig, pairConfig, h₁]
  exact
    { h with
      second_mem := hmem
      rep := fun b ↦ by rw [h₁]; exact h.rep b
      plaq_bound := fun μ ν x hne hP ↦ hc ▸ h.plaq_bound μ ν x hne hP
      second_size := hsize
      derived := hc ▸ h.derived }

/-- **`lem:restriction` at a finer scale with the condition (iv)**, for a given representative:
the restriction of a representative of `𝔘^c_{j'}(Y; α₀, α₁, γ₀)` is a representative of
`𝔘^c_j(X; 3λα₀, λα₁, λ²γ₀)`, `λ = a_j/a_{j'}` (the body of `restriction_pairSpace₂`). -/
theorem PairSpaceRep.restrict_finer {Y : Set (Tor (ellT S.L S.mT))}
    (hXY : X ⊆ Y) {j' : ℕ} (hjj : j < j') (hj'k : j' ≤ S.k)
    (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) j') Y) {α₀ α₁ γ₀ : ℝ} (hα₀ : 0 ≤ α₀)
    {q : PairOn (N := N) S Y} {U : SupportedConfig S (fineSet S Y) N}
    {A' : XBonds S Y → Mat} (h : PairSpaceRep Q j' Y α₀ α₁ γ₀ q U A') :
    PairSpaceRep Q j X (3 * (sp S.L S.k j / sp S.L S.k j') * α₀)
      (sp S.L S.k j / sp S.L S.k j' * α₁) ((sp S.L S.k j / sp S.L S.k j') ^ 2 * γ₀)
      (restrictPairTo S Y X q) (restrictRealTo S Y X U) (restrictFormTo S Y X A') := by
  have hlam := (div_pos (Lattices.sp_pos (k := S.k) S.Lpos j)
    (Lattices.sp_pos (k := S.k) S.Lpos j')).le
  refine (restriction_finer S hXY hjj hj'k hY hα₀ h.conditions).toRep
    ((restriction_derived S hXY hjj.le h.derived).mono ?_)
  nlinarith

end Representatives

/-! ### Another exponent -/

section Exponent

variable [NeZero N]

/-- The same setting with another exponent `β_d` (for the exponent `β_b` of the real points of
a regular family, Supplement `def:regular-families`(iii)). -/
def PairSetting.withExponent (Q : PairSetting hG S) (β : ℝ) (h₀ : 0 < β) (h₁ : β < 1) :
    PairSetting hG S :=
  { Q with βd := β, βd_pos := h₀, βd_lt_one := h₁ }

@[simp] theorem PairSetting.withExponent_βd (Q : PairSetting hG S) (β : ℝ) (h₀ : 0 < β)
    (h₁ : β < 1) : (Q.withExponent β h₀ h₁).βd = β := rfl

@[simp] theorem PairSetting.withExponent_Br (Q : PairSetting hG S) (β : ℝ) (h₀ : 0 < β)
    (h₁ : β < 1) : (Q.withExponent β h₀ h₁).Br = Q.Br := rfl

/-- **The conditions (i)–(iii) with another exponent**: only the size of the second entry
reads it (Core `def:pair-space`). -/
theorem PairConditions.withExponent {Q : PairSetting hG S} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))}
    {α₀ α₁ γ₀ : ℝ} {q : PairOn (N := N) S X}
    {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat}
    (h : PairConditions Q j X α₀ α₁ γ₀ q U A') {β : ℝ} (h₀ : 0 < β) (h₁ : β < 1)
    (hsize : IsOfSize S hG β X (supportedConfigValue S (fineSet S X) U) j γ₀ (formValue S X q.2)) :
    PairConditions (Q.withExponent β h₀ h₁) j X α₀ α₁ γ₀ q U A' :=
  { h with second_size := hsize }

end Exponent

/-! ### Restrictions in two steps -/

section Restrictions

variable {X' X : Set (Tor (ellT S.L S.mT))}

theorem restrictRealTo_restrictSupport (hX : X' ⊆ X) (U : Config N (SequenceAverages.N0 S)) :
    restrictRealTo S X X' (restrictSupport S (fineSet S X) U) =
      restrictSupport S (fineSet S X') U :=
  restrictSupport_congr fun μ x hx ↦
    support_config_value_on S _ U μ x ⟨preimage_mono hX hx.1, preimage_mono hX hx.2⟩

theorem restrictFormTo_restrictForm (hX : X' ⊆ X) (B : Form1 N (SequenceAverages.N0 S)) :
    restrictFormTo S X X' (restrictForm S X B) = restrictForm S X' B :=
  funext fun b ↦ formValue_on S _ (bond_mem_of_subset S hX b)

/-- Restricting the pair of the forms on `X` to `X' ⊆ X` gives their pair on `X'`. -/
theorem restrictPairTo_restrictPair (hX : X' ⊆ X)
    (V : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S)) :
    restrictPairTo S X X' (restrictPair S X V J) = restrictPair S X' V J :=
  Prod.ext (restrictRealTo_restrictSupport hX V) (restrictFormTo_restrictForm hX J)

end Restrictions

end RetainedSmallField

namespace Lattices.SeqDom.IsLocalShift

open RetainedSmallField

variable [NeZero N] {hG : G.LieInput} {A : SeqDom} {s : A.IsLocalShift}
  {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
  {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)}

omit [NeZero N] in
/-- The side of the grid of the scale `j + 1` of run B is that of the scale `j` of run A. -/
theorem gridSide_fine (s : A.IsLocalShift) (M j : ℕ) :
    gridSide s.fine M (j + 1) = gridSide A M j :=
  congrArg _ (sp_shift A j)

omit [NeZero N] in
/-- A domain of the scale `j` of run A is a union of cubes of the grid of the scale `j + 1` of
run B (the same grid, Supplement `def:two-local-sequences`). -/
theorem isCubeUnion_fine_of_isLocDomain (s : A.IsLocalShift) {j : ℕ}
    {X : Set (Tor (ellT A.L A.mT))} (hX : IsLocDomain A j X) :
    IsCubeUnion s.fine (gridSide s.fine (s.fine.L ^ s.fine.mM) (j + 1)) X := by
  rw [gridSide_fine]
  exact hX.isCubeUnion

/-- **A regular family from its points** (Supplement `def:regular-families`): (i), holomorphy,
(ii) at every point (`IsRegularPoint`), and (iii). -/
theorem IsRegularFamily.of_point {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {α₀ α₁ αr : ℝ}
    {U : Config N (SequenceAverages.N0 s.fine)} {F : ℂ → BaseForms N s.fine}
    (real_mem : ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X)) μ, U μ x ∈ G.carrier)
    (plaq : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet s.fine (plusDomain A X)) μ ν x →
      hs ((CoreLean.plaq U μ ν x : Mat) - 1) ≤ αr * (a0 s.fine / sp s.fine.L s.fine.k (j + 1)) ^ 2)
    (analyticAt : ∀ ϑ ∈ ball (0 : ℂ) 4,
      FormsAnalyticAt (S := s.fine) (plusDomain A X) (fun ϑ ↦ (F ϑ).withoutBase) ϑ)
    (point : ∀ ϑ ∈ ball (0 : ℂ) 4, s.IsRegularPoint QA QB Lt j X α₀ α₁ U (F ϑ))
    (real : ∀ t ∈ Icc (-2 : ℝ) 2, FormsReal (S := s.fine) G (plusDomain A X) (F t).withoutBase)
    (real_form_sup : ∀ t ∈ Icc (-2 : ℝ) 2,
      sp s.fine.L s.fine.k (j + 1) * sup1On s.fine (plusDomain A X) (F t).A ≤ α₁ / 2)
    (real_form_grad : ∀ t ∈ Icc (-2 : ℝ) 2,
      sp s.fine.L s.fine.k (j + 1) ^ 2 * supGradOn s.fine (plusDomain A X) U (F t).A ≤ α₁ / 2)
    (real_forms : ∀ t ∈ Icc (-2 : ℝ) 2,
      DivergenceFormsOn s.fine hG ((1 + QB.βd) / 2) (plusDomain A X) U
      (j + 1) (α₀ / 2) ((F t).second U) (F t).K (F t).ψ (F t).p)
    (real_pullForms : ∀ t ∈ Icc (-2 : ℝ) 2, DivergenceFormsOn A hG QA.βd X (s.twoRunAverage U) j
      (3 * α₀ / 4) ((s.pullForms U Lt (F t)).second (s.twoRunAverage U)) (s.pullForms U Lt (F t)).K
      (s.pullForms U Lt (F t)).ψ (s.pullForms U Lt (F t)).p) :
    s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F where
  real_mem := real_mem
  plaq := plaq
  analyticAt := analyticAt
  form_mem ϑ hϑ := (point ϑ hϑ).form_mem
  rep ϑ hϑ := (point ϑ hϑ).rep
  form_sup ϑ hϑ := (point ϑ hϑ).form_sup
  form_grad ϑ hϑ := (point ϑ hϑ).form_grad
  forms ϑ hϑ := (point ϑ hϑ).forms
  pullBack_rep ϑ hϑ := (point ϑ hϑ).pullBack_rep
  pullBack_forms ϑ hϑ := (point ϑ hϑ).pullBack_forms
  real := real
  real_form_sup := real_form_sup
  real_form_grad := real_form_grad
  real_forms := real_forms
  real_pullForms := real_pullForms

end Lattices.SeqDom.IsLocalShift

end CoreLean
