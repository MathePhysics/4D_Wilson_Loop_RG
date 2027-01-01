module

public import CoreLean.DT2
public import CoreLean.LR5
import CoreLean.CubeBall
import CoreLean.FieldBoundsCongr
import CoreLean.RegularOn
import CoreLean.SS4a
import CoreLean.WilsonLoop.Core.CurvatureIncrementLocal

/-!
# The numbers of fields and second entries on a domain — the data which they read

The three numbers of a field and the five numbers of the forms of a second entry on a set `X`
(Core `def:local-divergence-form`) read the real configuration on the bonds of `X`, the
`1`-forms on the bonds or the interior bonds of `X`, the `2`-forms on its plaquettes and the
`0`-forms on its sites. So data of the torus may be replaced by any extension of their
restriction to `X`, for instance by the extension `supportedConfigValue`, `formValue` of Core
`def:pair-space`. The transports of the Hölder numbers and the cells at the two sites of a pair
lie in the box of the pair, at every scale `j ≤ k`; no further size of the torus is assumed.

## Main statements

* `plaqIn_of_pairBox_ends`, `mem_fineSet_of_pairBox`: the cells at the two sites of a pair whose box
  lies in `X` lie in `X`.
* `holderNormOn_congr`: the Hölder numbers read the values and the transports of their pairs.
* `FieldBounds.congr_on`: the three numbers of a field read the field and the configuration on
  the bonds of `X`.
* `DivergenceFormsOn.congr_on`: the same for the forms of a second entry.
* `Ds2_congr_interior`: the divergence at the interior bonds of `X` reads the bonds and the
  plaquettes of `X`.
* `curv_congr_in`: the curvature on the plaquettes of a set reads the bonds of the set.

## References

Core `def:local-divergence-form`, `def:pair-space`, `def:current`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedVariational PairConcrete
  LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom}

/-- **The curvature on the plaquettes of a set reads the configuration on the bonds of the
set** (Core `def:current`). -/
theorem curv_congr_in {n : ℕ} [NeZero n] (a : ℂ) (hG : G.LieInput) {V W : Config N n}
    {F : Set (Site n)} (h : ∀ μ x, x ∈ bondsOf F μ → V μ x = W μ x) {μ ν : Fin 4} {x : Site n}
    (hP : PlaqIn F μ ν x) : curv a hG V μ ν x = curv a hG W μ ν x := by
  rw [curv, curv, plaq_congr_in h hP]

section Boxes

variable {X : Set (Tor (ellT S.L S.mT))} {x x' : Site (SequenceAverages.N0 S)}

/-- The plaquettes at the two sites of a pair whose box lies in `X` lie in `X`: the two endpoints
of `plaqIn_of_pairBox`. -/
theorem plaqIn_of_pairBox_ends {μ ν : Fin 4}
    (hP : pairBox S (squareOffsets μ ν) (squareOffsets_nonempty μ ν) x x' ⊆ X)
    (hn : 4 * Blocks.d1 x x' < SequenceAverages.N0 S) :
    PlaqIn (fineSet S X) μ ν x ∧ PlaqIn (fineSet S X) μ ν x' :=
  ⟨plaqIn_of_pairBox (by rw [Transports.d1_self, zero_add]) hn hP,
    plaqIn_of_pairBox (by rw [Transports.d1_self, add_zero]) hn hP⟩

/-- The two sites of a pair whose box lies in `X` lie in `X`. -/
theorem mem_fineSet_of_pairBox (hP : pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X)
    (hn : 4 * Blocks.d1 x x' < SequenceAverages.N0 S) : x ∈ fineSet S X ∧ x' ∈ fineSet S X := by
  have site (p : Site (SequenceAverages.N0 S))
      (hp : Blocks.d1 x p + Blocks.d1 p x' = Blocks.d1 x x') : p ∈ fineSet S X := by
    have h : offSite S p 0 ∈ fineSet S X :=
      hP (pairBox_offset S siteOffsets_nonempty (by simp [siteOffsets]) hp hn)
    rwa [offSite_zero] at h
  exact ⟨site x (by rw [Transports.d1_self, zero_add]),
    site x' (by rw [Transports.d1_self, add_zero])⟩

end Boxes

/-- **The Hölder numbers read the values at the sites and the transports of their pairs**
(Core `eq:holder`). -/
theorem holderNormOn_congr {n : ℕ} [NeZero n] {ι : Type*} {L j : ℕ} {U U' : Config N n} {β : ℝ}
    {f f' : ι → Site n → Matrix (Fin N) (Fin N) ℂ} {P : ι → Site n → Site n → Prop}
    (h : ∀ i x x' γ, P i x x' → Blocks.d1 x x' ≤ L ^ j → Transports.IsShortest x x' γ →
      f' i x = f i x ∧ f' i x' = f i x' ∧ U'.hol γ = U.hol γ) :
    holderNormOn L j U' β f' P = holderNormOn L j U β f P := by
  refine congrArg sSup (Set.ext fun t ↦ ⟨?_, ?_⟩)
  · rintro ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
    obtain ⟨e, e', eγ⟩ := h i x x' γ hP hd hγ
    exact ⟨i, x, x', γ, hP, hne, hd, hγ, by rw [e, e', eγ]⟩
  · rintro ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
    obtain ⟨e, e', eγ⟩ := h i x x' γ hP hd hγ
    exact ⟨i, x, x', γ, hP, hne, hd, hγ, by rw [e, e', eγ]⟩

/-- A supremum reads the values at the points of its set. -/
theorem supOn_congr {α : Type*} {P : α → Prop} {f f' : α → ℝ} (h : ∀ a, P a → f' a = f a) :
    supOn P f' = supOn P f :=
  congrArg sSup (image_congr h)

variable {X : Set (Tor (ellT S.L S.mT))} {U U' : Config N (SequenceAverages.N0 S)} {j : ℕ}

/-- **`D^*_U K` at an interior bond of `X` reads `U` on the bonds and `K` on the plaquettes of
`X`** (Core `def:differences`). -/
theorem Ds2_congr_interior [NeZero N] {K K' : Form2 N (SequenceAverages.N0 S)}
    (hU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U' μ x = U μ x)
    (hK : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → K' μ ν x = K μ ν x) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hI : IsInteriorBond S (fineSet S X) μ x) :
    Ds2 (aC S) U' K' μ x = Ds2 (aC S) U K μ x := by
  have h := (Ds2_D0_interior S hU hI K' 0).1
  refine h.trans (Finset.sum_congr rfl fun ν _ ↦ ?_)
  split_ifs with hν
  · obtain ⟨h₁, h₂⟩ := hI.2 ν hν
    simp only [Dbw, hK ν μ _ hν (plaqIn_swap h₁), hK ν μ _ hν (plaqIn_swap h₂)]
  · rfl

/-- **The three numbers of a field on `X` read the field and the configuration on the bonds of
`X`**, at every scale `j ≤ k`. -/
theorem FieldBounds.congr_on [NeZero N] (hjk : j ≤ S.k) {β h : ℝ}
    {H H' : Form1 N (SequenceAverages.N0 S)}
    (hU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U' μ x = U μ x)
    (hH : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → H' μ x = H μ x) (hF : FieldBounds S X j U β h H) :
    FieldBounds S X j U' β h H' := by
  have grad {μ ν x} (hP : PlaqIn (fineSet S X) μ ν x) :
      Transports.gradU (aC S) U' H' (μ, ν) x = Transports.gradU (aC S) U H (μ, ν) x := by
    simp only [Transports.gradU, Dfw, hU μ x ⟨hP.1, hP.2.1⟩, hH ν x ⟨hP.1, hP.2.2.1⟩,
      hH ν _ ⟨hP.2.1, hP.2.2.2⟩]
  have e₁ : sup1On S X H' = sup1On S X H := supOn_congr fun q hq ↦ by rw [hH q.1 q.2 hq]
  have e₂ : supGradOn S X U' H' = supGradOn S X U H := supOn_congr fun q hq ↦ by rw [grad hq]
  have e₃ : holderGradOn S X j U' β H' = holderGradOn S X j U β H :=
    holderNormOn_congr fun q x x' γ hP hd hγ ↦
      have hn := fourD1_lt S hjk hd
      have hc := plaqIn_of_pairBox_ends hP hn
      ⟨grad hc.1, grad hc.2, hol_of_pairBox S _ (by simp [squareOffsets]) hγ hn hP hU⟩
  exact ⟨by rw [e₁]; exact hF.sup, by rw [e₂]; exact hF.grad, by rw [e₃]; exact hF.holder⟩

/-- **The forms of a second entry on `X` are read on `X`** (Core `def:local-divergence-form`):
the configuration on the bonds, `K` on the plaquettes, `ψ` on the sites, and the second entry
and `p` on the interior bonds of `X`, at every scale `j ≤ k`. -/
theorem DivergenceFormsOn.congr_on [NeZero N] {hG : G.LieInput} (hjk : j ≤ S.k) {β γ : ℝ}
    {J J' : Form1 N (SequenceAverages.N0 S)} {K K' : Form2 N (SequenceAverages.N0 S)}
    {ψ ψ' : Form0 N (SequenceAverages.N0 S)} {p p' : Form1 N (SequenceAverages.N0 S)}
    (hU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → U' μ x = U μ x)
    (hJ : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → J' μ x = J μ x)
    (hK : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → K' μ ν x = K μ ν x)
    (hψ : ∀ x ∈ fineSet S X, ψ' x = ψ x)
    (hp : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → p' μ x = p μ x)
    (h : DivergenceFormsOn S hG β X U j γ J K ψ p) :
    DivergenceFormsOn S hG β X U' j γ J' K' ψ' p' := by
  have hol {O : Finset (Fin 4 → ℤ)} {hO : O.Nonempty} (h₀ : 0 ∈ O) {x x' γ'}
      (hP : pairBox S O hO x x' ⊆ X) (hd : Blocks.d1 x x' ≤ S.L ^ j)
      (hγ : Transports.IsShortest x x' γ') : U'.hol γ' = U.hol γ' :=
    hol_of_pairBox S hO h₀ hγ (fourD1_lt S hjk hd) hP hU
  have e₁ : sup2On S X K' = sup2On S X K :=
    supOn_congr fun q hq ↦ by rw [hK _ _ _ hq.1 hq.2]
  have e₂ : holder2On S X j U' β K' = holder2On S X j U β K :=
    holderNormOn_congr fun q x x' γ' hP hd hγ ↦
      have hc := plaqIn_of_pairBox_ends hP.2 (fourD1_lt S hjk hd)
      ⟨hK _ _ _ hP.1 hc.1, hK _ _ _ hP.1 hc.2, hol (by simp [squareOffsets]) hP.2 hd hγ⟩
  have e₃ : sup0On S X ψ' = sup0On S X ψ := supOn_congr fun x hx ↦ by rw [hψ x hx]
  have e₄ : holder0On S X j U' β ψ' = holder0On S X j U β ψ :=
    holderNormOn_congr fun q x x' γ' hP hd hγ ↦
      have hc := mem_fineSet_of_pairBox hP (fourD1_lt S hjk hd)
      ⟨hψ _ hc.1, hψ _ hc.2, hol (by simp [siteOffsets]) hP hd hγ⟩
  have e₅ : supInteriorOn S X p' = supInteriorOn S X p :=
    supOn_congr fun q hq ↦ by rw [hp _ _ hq]
  exact
    { K_mem := fun μ ν x hne hP ↦ hK μ ν x hne hP ▸ h.K_mem μ ν x hne hP
      ψ_mem := fun x hx ↦ hψ x hx ▸ h.ψ_mem x hx
      p_mem := fun μ x hI ↦ hp μ x hI ▸ h.p_mem μ x hI
      eq := fun μ x hI ↦ by
        have hD₀ : D0 (aC S) U ψ' μ x = D0 (aC S) U ψ μ x := by
          simp only [D0, Dfw, hψ _ hI.1.1, hψ _ hI.1.2]
        rw [Ds2_congr_interior hU hK hI, (Ds2_D0_interior S hU hI K' ψ').2, hD₀, hJ μ x hI,
          hp μ x hI, h.eq μ x hI]
      K_sup := by rw [e₁]; exact h.K_sup
      K_holder := by rw [e₂]; exact h.K_holder
      ψ_sup := by rw [e₃]; exact h.ψ_sup
      ψ_holder := by rw [e₄]; exact h.ψ_holder
      p_sup := by rw [e₅]; exact h.p_sup
      K_skew := fun μ ν x hne hP ↦ by
        rw [hK μ ν x hne hP, hK ν μ x hne.symm (plaqIn_swap hP), h.K_skew μ ν x hne hP] }

end CoreLean.RetainedSmallField
