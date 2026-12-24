module

public import CoreLean.FieldBoundsCongr
public import CoreLean.CubeBall

@[expose] public section

/-! # The forms of the second entry are read on the domain only

BALABAN_CORE.tex, `def:local-divergence-form`: the forms `(K, ψ, p)` of a second entry of the size `γ` at scale `j` on `X`
are forms on `X`. In Lean they are forms on the torus, and `DivergenceFormsOn` reads them on `X` only: `K` on the
plaquettes of `X` (its values in `𝔤^c`, its supremum, its Hölder numbers over the pairs whose box lies in `X`, whose
plaquettes lie in `X` by `pair_bonds_of_box`, and `D^*_UK` at the interior bonds of `X`, whose plaquettes lie in `X`),
`ψ` on the sites of `X`. So forms which agree with them there are forms of the same second entry
(`DivergenceFormsOn.congr_forms`); in particular the restrictions of `K` and `ψ` to `X` (zero elsewhere).
* `plaqIn_of_box`, `sites_of_box`, `sup2On_congr`, `holder2On_congr`, `sup0On_congr`,
  `holder0On_congr`, `DivergenceFormsOn.congr_forms`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete

variable {N : ℕ} [NeZero N] {S : SeqDom}

omit [NeZero N] in
/-- **The plaquettes of a pair whose box lies in `X` lie in `X`.** -/
theorem plaqIn_of_box {X : Set (Tor (ellT S.L S.mT))} {μ ν : Fin 4} {x x' : Site (SequenceAverages.N0 S)}
    (hP : pairBox S (squareOffsets μ ν) (squareOffsets_nonempty μ ν) x x' ⊆ X)
    (hN : 2 * (Blocks.d1 x x' + 2) < SequenceAverages.N0 S) :
    PlaqIn (fineSet S X) μ ν x ∧ PlaqIn (fineSet S X) μ ν x' := by
  obtain ⟨⟨⟨h0, hν⟩, ⟨hμ, hμν⟩⟩, ⟨⟨k0, kν⟩, ⟨kμ, kμν⟩⟩⟩ := pair_bonds_of_box S hP hN
  exact ⟨⟨h0, hμ, hν, hμν⟩, ⟨k0, kμ, kν, kμν⟩⟩

omit [NeZero N] in
/-- **The sites of a pair whose box lies in `X` lie in `X`.** -/
theorem sites_of_box {X : Set (Tor (ellT S.L S.mT))} {x x' : Site (SequenceAverages.N0 S)}
    (hP : pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X)
    (hN : 2 * (Blocks.d1 x x' + 2) < SequenceAverages.N0 S) :
    x ∈ fineSet S X ∧ x' ∈ fineSet S X := by
  have hN4 : 4 < SequenceAverages.N0 S := by omega
  have m0 : (0 : Fin 4 → ℤ) ∈ siteOffsets := by simp [siteOffsets]
  have hr : ∀ κ, 0 ≤ (0 : Fin 4 → ℤ) κ ∧ (0 : Fin 4 → ℤ) κ ≤ 2 := fun κ => by simp
  have l := hP (corner_mem_pairBox_left S siteOffsets_nonempty m0 hr hN4 x x')
  have r := hP (corner_mem_pairBox_right S siteOffsets_nonempty m0 hr x x' hN)
  rw [offSite_zero] at l r
  exact ⟨l, r⟩

omit [NeZero N] in
theorem sup2On_congr {X : Set (Tor (ellT S.L S.mT))} {K K' : Form2 N (SequenceAverages.N0 S)}
    (hKK : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → K μ ν x = K' μ ν x) : sup2On S X K = sup2On S X K' := by
  unfold sup2On supOn
  congr 1
  exact Set.image_congr fun q hq => by rw [hKK _ _ _ hq.1 hq.2]

theorem holder2On_congr {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {U : Config N (SequenceAverages.N0 S)} {β : ℝ}
    {K K' : Form2 N (SequenceAverages.N0 S)} (hN : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S)
    (hKK : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → K μ ν x = K' μ ν x) :
    holder2On S X j U β K = holder2On S X j U β K' := by
  have key : ∀ (i : Fin 4 × Fin 4) (x x' : Site (SequenceAverages.N0 S)),
      (i.1 ≠ i.2 ∧ pairBox S (squareOffsets i.1 i.2) (squareOffsets_nonempty _ _) x x' ⊆ X) →
      Blocks.d1 x x' ≤ S.L ^ j → K i.1 i.2 x = K' i.1 i.2 x ∧ K i.1 i.2 x' = K' i.1 i.2 x' := by
    rintro ⟨μ, ν⟩ x x' ⟨hμν, hP⟩ hd
    obtain ⟨a, b⟩ := plaqIn_of_box hP (by omega)
    exact ⟨hKK μ ν x hμν a, hKK μ ν x' hμν b⟩
  have hset : holderTermsOn S.L j U β (fun q : Fin 4 × Fin 4 => K q.1 q.2)
      (fun q x x' => q.1 ≠ q.2 ∧ pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X) =
      holderTermsOn S.L j U β (fun q : Fin 4 × Fin 4 => K' q.1 q.2)
      (fun q x x' => q.1 ≠ q.2 ∧ pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X) := by
    ext t
    constructor
    · rintro ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
      obtain ⟨e1, e2⟩ := key i x x' hP hd
      exact ⟨i, x, x', γ, hP, hne, hd, hγ, by simp only [e1, e2]⟩
    · rintro ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
      obtain ⟨e1, e2⟩ := key i x x' hP hd
      exact ⟨i, x, x', γ, hP, hne, hd, hγ, by simp only [e1, e2]⟩
  rw [holder2On, holder2On, holderNormOn, holderNormOn, hset]

omit [NeZero N] in
theorem sup0On_congr {X : Set (Tor (ellT S.L S.mT))} {ψ ψ' : Form0 N (SequenceAverages.N0 S)}
    (hψψ : ∀ x ∈ fineSet S X, ψ x = ψ' x) : sup0On S X ψ = sup0On S X ψ' := by
  unfold sup0On supOn
  congr 1
  exact Set.image_congr fun x hx => by rw [hψψ x hx]

theorem holder0On_congr {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {U : Config N (SequenceAverages.N0 S)} {β : ℝ}
    {ψ ψ' : Form0 N (SequenceAverages.N0 S)} (hN : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S)
    (hψψ : ∀ x ∈ fineSet S X, ψ x = ψ' x) : holder0On S X j U β ψ = holder0On S X j U β ψ' := by
  have hset : holderTermsOn S.L j U β (fun _ : Unit => ψ)
      (fun _ x x' => pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X) =
      holderTermsOn S.L j U β (fun _ : Unit => ψ')
      (fun _ x x' => pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X) := by
    ext t
    constructor
    · rintro ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
      obtain ⟨a, b⟩ := sites_of_box hP (by omega)
      exact ⟨i, x, x', γ, hP, hne, hd, hγ, by simp only [hψψ x a, hψψ x' b]⟩
    · rintro ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
      obtain ⟨a, b⟩ := sites_of_box hP (by omega)
      exact ⟨i, x, x', γ, hP, hne, hd, hγ, by simp only [hψψ x a, hψψ x' b]⟩
  rw [holder0On, holder0On, holderNormOn, holderNormOn, hset]

/-- **Forms which agree with those of a second entry on the plaquettes and sites of `X` are forms of it** (see the
module documentation). -/
theorem DivergenceFormsOn.congr_forms {G : GaugeGroup N} {hG : G.LieInput} {βd : ℝ} {X : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {j : ℕ} {γ : ℝ} {J : Form1 N (SequenceAverages.N0 S)}
    {K K' : Form2 N (SequenceAverages.N0 S)} {ψ ψ' : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    (hdiv : DivergenceFormsOn S hG βd X U j γ J K ψ p) (hN : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S)
    (hKK : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → K μ ν x = K' μ ν x)
    (hψψ : ∀ x ∈ fineSet S X, ψ x = ψ' x) : DivergenceFormsOn S hG βd X U j γ J K' ψ' p := by
  refine ⟨fun μ ν x hμν hP => (hKK μ ν x hμν hP) ▸ hdiv.K_mem μ ν x hμν hP, fun x hx => (hψψ x hx) ▸ hdiv.ψ_mem x hx,
    hdiv.p_mem, fun μ x hI => ?_, (sup2On_congr hKK) ▸ hdiv.K_sup, (holder2On_congr hN hKK) ▸ hdiv.K_holder,
    (sup0On_congr hψψ) ▸ hdiv.ψ_sup, (holder0On_congr hN hψψ) ▸ hdiv.ψ_holder, hdiv.p_sup,
    fun μ ν x hμν hP => by
      rw [← hKK μ ν x hμν hP, ← hKK ν μ x hμν.symm (plaqIn_swap hP)]; exact hdiv.K_skew μ ν x hμν hP⟩
  rw [hdiv.eq μ x hI]
  have hD : Ds2 (aC S) U K μ x = Ds2 (aC S) U K' μ x := by
    unfold Ds2
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs with hνμ
    · obtain ⟨p1, p2⟩ := hI.2 ν hνμ
      unfold Dbw
      rw [hKK ν μ x hνμ (plaqIn_swap p1), hKK ν μ (x - unit _ ν) hνμ (plaqIn_swap p2)]
    · rfl
  have hψ : D0 (aC S) U ψ μ x = D0 (aC S) U ψ' μ x := by
    unfold D0 Dfw
    rw [hψψ x hI.1.1, hψψ (x + unit _ μ) hI.1.2]
  rw [hD, hψ]

end RetainedSmallField
end CoreLean
