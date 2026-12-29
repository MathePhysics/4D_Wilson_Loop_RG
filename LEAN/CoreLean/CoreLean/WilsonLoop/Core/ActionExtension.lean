module

public import CoreLean.WilsonLoop.Core.CollectedRegroup
public import CoreLean.WilsonLoop.Core.EffectiveAction
public import CoreLean.WilsonLoop.Core.OldTermsLink

@[expose] public section

/-!
# The effective action of a term after a step

Core, the proof of `thm:step-density`: the data of the effective action of the order `n + 1` which a step makes from those of the order `n`, by the families of
the scale `n + 1`, the cut-off function `φ_{n+1}`, and a new constant; and the comparison of the parts of the two actions at one configuration.

* `DensityCouplings.extend`, `TermAction.extend`: the data of the order `n + 1`.
* `TermAction.weight_extend`: "The weight of the action".
* `TermAction.regularPart_extend`, `TermAction.boundaryPart_extend`, `TermAction.relicPart_extend`: the parts at the scales `j ≤ n` are those of the old term.
* `TermAction.rPart_extend`: "The terms of the operation of the old scales".
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes

variable {N : ℕ} {C : CubeSystem} {P : Type*} {n : ℕ}

/-- **The data shared by the terms after a step**: the coefficients and the two families of regular terms at the scale `n + 1`. -/
def DensityCouplings.extend (D : DensityCouplings N C) (n : ℕ) (β βc : ℝ) (E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj)) :
    DensityCouplings N C where
  coupling := D.coupling
  β := Function.update D.β (n + 1) β
  βc := Function.update D.βc (n + 1) βc
  E := Function.update D.E (n + 1) E
  Ec := Function.update D.Ec (n + 1) Ec

/-- **The data of the effective action of a term after a step**: the cut-off function `φ_{n+1}`, the families of `𝐑`-terms and of boundary terms at the
scale `n + 1`, the domains collected for the new label, and the new constant. -/
def TermAction.extend (T : TermAction N C P) (ℓ' : Label C (n + 1)) (ρ : CollectionRadii) (φ : Site C.size → ℝ)
    (R : (hj : n + 1 ≤ C.k) → RTermFamily N (C.pi (n + 1) hj)) (B : (hj : n + 1 ≤ C.k) → BoundaryFamily N (C.pi (n + 1) hj) (n + 1) P) (e : ℝ) :
    TermAction N C P where
  cutoff := Function.update T.cutoff (n + 1) φ
  R := Function.update T.R (n + 1) R
  collected := fun j hj => ℓ'.collectedDomains ρ j hj
  B := Function.update T.B (n + 1) B
  const := e
  relic := T.relic

/-! ### The entries of the extended data -/

section Entries

variable (D : DensityCouplings N C) (T : TermAction N C P) (ℓ' : Label C (n + 1)) (ρ : CollectionRadii) (φ : Site C.size → ℝ)
  (R : (hj : n + 1 ≤ C.k) → RTermFamily N (C.pi (n + 1) hj)) (B : (hj : n + 1 ≤ C.k) → BoundaryFamily N (C.pi (n + 1) hj) (n + 1) P) (e β βc : ℝ)
  (E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj)) {j : ℕ}

theorem DensityCouplings.extend_β_self : (D.extend n β βc E Ec).β (n + 1) = β := by
  change Function.update D.β (n + 1) β (n + 1) = β
  exact Function.update_self ..

theorem DensityCouplings.extend_βc_self : (D.extend n β βc E Ec).βc (n + 1) = βc := by
  change Function.update D.βc (n + 1) βc (n + 1) = βc
  exact Function.update_self ..

theorem DensityCouplings.extend_E_self (hj : n + 1 ≤ C.k) : (D.extend n β βc E Ec).E (n + 1) hj = E hj := by
  change Function.update D.E (n + 1) E (n + 1) hj = E hj
  rw [Function.update_self]

theorem DensityCouplings.extend_Ec_self (hj : n + 1 ≤ C.k) : (D.extend n β βc E Ec).Ec (n + 1) hj = Ec hj := by
  change Function.update D.Ec (n + 1) Ec (n + 1) hj = Ec hj
  rw [Function.update_self]

theorem DensityCouplings.extend_β_of_ne (h : j ≠ n + 1) : (D.extend n β βc E Ec).β j = D.β j := by
  change Function.update D.β (n + 1) β j = D.β j
  exact Function.update_of_ne h ..

theorem DensityCouplings.extend_βc_of_ne (h : j ≠ n + 1) : (D.extend n β βc E Ec).βc j = D.βc j := by
  change Function.update D.βc (n + 1) βc j = D.βc j
  exact Function.update_of_ne h ..

theorem DensityCouplings.extend_E_of_ne (h : j ≠ n + 1) (hj : j ≤ C.k) : (D.extend n β βc E Ec).E j hj = D.E j hj := by
  change Function.update D.E (n + 1) E j hj = D.E j hj
  rw [Function.update_of_ne h]

theorem DensityCouplings.extend_Ec_of_ne (h : j ≠ n + 1) (hj : j ≤ C.k) : (D.extend n β βc E Ec).Ec j hj = D.Ec j hj := by
  change Function.update D.Ec (n + 1) Ec j hj = D.Ec j hj
  rw [Function.update_of_ne h]

theorem TermAction.extend_cutoff_self : (T.extend ℓ' ρ φ R B e).cutoff (n + 1) = φ := by
  change Function.update T.cutoff (n + 1) φ (n + 1) = φ
  exact Function.update_self ..

theorem TermAction.extend_cutoff_of_ne (h : j ≠ n + 1) : (T.extend ℓ' ρ φ R B e).cutoff j = T.cutoff j := by
  change Function.update T.cutoff (n + 1) φ j = T.cutoff j
  exact Function.update_of_ne h ..

theorem TermAction.extend_R_self (hj : n + 1 ≤ C.k) : (T.extend ℓ' ρ φ R B e).R (n + 1) hj = R hj := by
  change Function.update T.R (n + 1) R (n + 1) hj = R hj
  rw [Function.update_self]

theorem TermAction.extend_R_of_ne (h : j ≠ n + 1) (hj : j ≤ C.k) : (T.extend ℓ' ρ φ R B e).R j hj = T.R j hj := by
  change Function.update T.R (n + 1) R j hj = T.R j hj
  rw [Function.update_of_ne h]

theorem TermAction.extend_B_self (hj : n + 1 ≤ C.k) : (T.extend ℓ' ρ φ R B e).B (n + 1) hj = B hj := by
  change Function.update T.B (n + 1) B (n + 1) hj = B hj
  rw [Function.update_self]

theorem TermAction.extend_B_of_ne (h : j ≠ n + 1) (hj : j ≤ C.k) : (T.extend ℓ' ρ φ R B e).B j hj = T.B j hj := by
  change Function.update T.B (n + 1) B j hj = T.B j hj
  rw [Function.update_of_ne h]

end Entries

namespace TermAction

variable (T : TermAction N C P) (D : DensityCouplings N C) {ℓ : Label C n} {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))
  (ρ : CollectionRadii) (φ : Site C.size → ℝ) (R : (hj : n + 1 ≤ C.k) → RTermFamily N (C.pi (n + 1) hj))
  (B : (hj : n + 1 ≤ C.k) → BoundaryFamily N (C.pi (n + 1) hj) (n + 1) P) (e β βc : ℝ)
  (E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj)) {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput)

/-- **The weight of the action** (Core, the proof of `thm:step-density`): with `c = g_n^{-2} − g_{n+1}^{-2} − β − β^c`,
`−A(g_n(·)^{-2}, U) + c A(φ_{n+1}, U) = −A(g_{n+1}(·)^{-2}, U) − (β + β^c) A(φ_{n+1}, U)`. -/
theorem weight_extend (g : ℕ → ℝ) (U : Config N C.size) :
    -weightedAction (invCouplingSq g T.cutoff n) U + (((g n ^ 2)⁻¹ - (g (n + 1) ^ 2)⁻¹ - β - βc : ℝ) : ℂ) * weightedAction φ U =
      -weightedAction (invCouplingSq g (T.extend (ℓ.step σ hLR) ρ φ R B e).cutoff (n + 1)) U - ((β + βc : ℝ) : ℂ) * weightedAction φ U := by
  have h1 : invCouplingSq g (T.extend (ℓ.step σ hLR) ρ φ R B e).cutoff (n + 1) =
      invCouplingSq g T.cutoff n - ((g n ^ 2)⁻¹ - (g (n + 1) ^ 2)⁻¹) • φ := by
    funext x
    rw [invCouplingSq_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine congrArg₂ (fun s t : ℝ => s - t) ?_ (congrArg (fun t : ℝ => ((g n ^ 2)⁻¹ - (g (n + 1) ^ 2)⁻¹) * t) (congrFun (T.extend_cutoff_self (ℓ.step σ hLR) ρ φ R B e) x))
    rw [invCouplingSq_eq, invCouplingSq_eq]
    refine congrArg (fun t : ℝ => (g n ^ 2)⁻¹ + t) (sum_congr rfl fun j hj => ?_)
    have hne : j + 1 ≠ n + 1 := by have := mem_range.1 hj; omega
    exact congrArg (fun t : ℝ => ((g j ^ 2)⁻¹ - (g (j + 1) ^ 2)⁻¹) * (1 - t)) (congrFun (T.extend_cutoff_of_ne (ℓ.step σ hLR) ρ φ R B e hne) x)
  rw [h1, weightedAction_sub, weightedAction_smul]
  push_cast
  ring

/-- The set `Λ_j^{∼-1}` at the scales `j ≤ n` is that of the old label. -/
theorem _root_.CoreLean.WilsonLoop.Label.step_innerΛ_of_ne {j : ℕ} (hj : j ≤ C.k) (h : j ≠ n + 1) : (ℓ.step σ hLR).innerΛ j hj = ℓ.innerΛ j hj :=
  congrArg (fun s => (C.r j hj).shrinkSites s 1) (Label.step_Λ_of_ne σ hLR h)

/-- The part of the regular terms of one scale, over the points of a set. -/
def _root_.CoreLean.WilsonLoop.DensityCouplings.regularAt (D : DensityCouplings N C) (j : ℕ) (hj : j ≤ C.k) (Λ Λi : Finset (Site C.size))
    (U : Config N C.size) : ℂ :=
  ∑ z ∈ (C.cells j hj).pointsIn Λi,
    ((D.E j hj).sumIn a hG Λ U z - (D.E j hj).sumIn a hG Λ 1 z + ((D.Ec j hj).sumIn a hG Λ U z - (D.Ec j hj).sumIn a hG Λ 1 z))

/-- **The regular part after a step** (Core, the proof of `thm:step-density`): that of the old term and the part of the scale `n + 1`. -/
theorem regularPart_extend (U : Config N C.size) :
    (T.extend (ℓ.step σ hLR) ρ φ R B e).regularPart (D.extend n β βc E Ec) (ℓ.step σ hLR) a hG U =
      T.regularPart D ℓ a hG U + ((D.extend n β βc E Ec).regularAt a hG (n + 1) hk ((ℓ.step σ hLR).Λ (n + 1)) ((ℓ.step σ hLR).innerΛ (n + 1) hk) U -
        ((β + βc : ℝ) : ℂ) * weightedAction φ U) := by
  unfold regularPart
  rw [Fin.sum_univ_castSucc]
  refine congrArg₂ (fun x y : ℂ => x + y) (sum_congr rfl fun j _ => ?_) ?_
  · have hne : (j : ℕ) + 1 ≠ n + 1 := by have := j.isLt; omega
    have hj := ℓ.succ_le_k j
    have hE : (D.extend n β βc E Ec).E (j + 1) hj = D.E (j + 1) hj := D.extend_E_of_ne β βc E Ec hne hj
    have hEc : (D.extend n β βc E Ec).Ec (j + 1) hj = D.Ec (j + 1) hj := D.extend_Ec_of_ne β βc E Ec hne hj
    have hβ : (D.extend n β βc E Ec).β (j + 1) = D.β (j + 1) := D.extend_β_of_ne β βc E Ec hne
    have hβc : (D.extend n β βc E Ec).βc (j + 1) = D.βc (j + 1) := D.extend_βc_of_ne β βc E Ec hne
    have hφ : (T.extend (ℓ.step σ hLR) ρ φ R B e).cutoff (j + 1) = T.cutoff (j + 1) := T.extend_cutoff_of_ne (ℓ.step σ hLR) ρ φ R B e hne
    change (D.extend n β βc E Ec).regularAt a hG (j + 1) hj ((ℓ.step σ hLR).Λ (j + 1)) ((ℓ.step σ hLR).innerΛ (j + 1) hj) U -
        (((D.extend n β βc E Ec).β (j + 1) + (D.extend n β βc E Ec).βc (j + 1) : ℝ) : ℂ) *
          weightedAction ((T.extend (ℓ.step σ hLR) ρ φ R B e).cutoff (j + 1)) U =
      D.regularAt a hG (j + 1) hj (ℓ.Λ (j + 1)) (ℓ.innerΛ (j + 1) hj) U - ((D.β (j + 1) + D.βc (j + 1) : ℝ) : ℂ) * weightedAction (T.cutoff (j + 1)) U
    rw [Label.step_innerΛ_of_ne σ hLR hj hne, Label.step_Λ_of_ne σ hLR hne, hβ, hβc, hφ]
    unfold DensityCouplings.regularAt
    rw [hE, hEc]
  · have hβ : (D.extend n β βc E Ec).β (n + 1) = β := D.extend_β_self β βc E Ec
    have hβc : (D.extend n β βc E Ec).βc (n + 1) = βc := D.extend_βc_self β βc E Ec
    have hφ : (T.extend (ℓ.step σ hLR) ρ φ R B e).cutoff (n + 1) = φ := T.extend_cutoff_self (ℓ.step σ hLR) ρ φ R B e
    change _ - (((D.extend n β βc E Ec).β (n + 1) + (D.extend n β βc E Ec).βc (n + 1) : ℝ) : ℂ) *
      weightedAction ((T.extend (ℓ.step σ hLR) ρ φ R B e).cutoff (n + 1)) U = _
    rw [hβ, hβc, hφ]
    rfl

/-- **The boundary part after a step**: that of the old term and the boundary terms of the scale `n + 1`. -/
theorem boundaryPart_extend (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) :
    (T.extend (ℓ.step σ hLR) ρ φ R B e).boundaryPart (ℓ.step σ hLR) a hG U F p h =
      T.boundaryPart ℓ a hG U F p h + ∑ X ∈ (ℓ.step σ hLR).boundaryDomains (Fin.last n), B hk X (PairOn.ofCurrent a hG _ U) F p 1 fun i ↦ h (i + 1) := by
  unfold boundaryPart
  rw [Fin.sum_univ_castSucc]
  refine congrArg₂ (fun x y : ℂ => x + y) (sum_congr rfl fun j _ => ?_) ?_
  · have hne : (j : ℕ) + 1 ≠ n + 1 := by have := j.isLt; omega
    have hB : (T.extend (ℓ.step σ hLR) ρ φ R B e).B (j + 1) (ℓ.succ_le_k j) = T.B (j + 1) (ℓ.succ_le_k j) :=
      T.extend_B_of_ne (ℓ.step σ hLR) ρ φ R B e hne (ℓ.succ_le_k j)
    have hd : (ℓ.step σ hLR).boundaryDomains j.castSucc = ℓ.boundaryDomains j := by
      have h1 : (ℓ.step σ hLR).Ω (j + 1) = ℓ.Ω (j + 1) := Label.step_Ω_of_ne σ hLR hne
      have h2 : (ℓ.step σ hLR).enlargedZ (j + 1) (ℓ.succ_le_k j) = ℓ.enlargedZ (j + 1) (ℓ.succ_le_k j) :=
        congrArg (fun s => (C.r (j + 1) (ℓ.succ_le_k j)).unionSites (enlargeIter 1 ((C.r (j + 1) (ℓ.succ_le_k j)).inner s)ᶜ)) (Label.step_Λ_of_ne σ hLR hne)
      ext X
      constructor
      · intro hX
        obtain ⟨hX1, hX2, hX3⟩ := mem_filter.1 hX
        exact mem_filter.2 ⟨hX1, h1 ▸ hX2, h2 ▸ hX3⟩
      · intro hX
        obtain ⟨hX1, hX2, hX3⟩ := mem_filter.1 hX
        exact mem_filter.2 ⟨hX1, h1.symm ▸ hX2, h2.symm ▸ hX3⟩
    refine (sum_congr hd fun X _ => ?_)
    exact congrArg (fun f : BoundaryFamily N (C.pi (j + 1) (ℓ.succ_le_k j)) (j + 1) P => f X (PairOn.ofCurrent a hG _ U) F p 1 fun i ↦ h (i + 1)) hB
  · have hB : (T.extend (ℓ.step σ hLR) ρ φ R B e).B (n + 1) hk = B hk := T.extend_B_self (ℓ.step σ hLR) ρ φ R B e hk
    exact sum_congr rfl fun X _ =>
      congrArg (fun f : BoundaryFamily N (C.pi (n + 1) hk) (n + 1) P => f X (PairOn.ofCurrent a hG _ U) F p 1 fun i ↦ h (i + 1)) hB

/-- **The relic part after a step** is that of the old term: a step keeps the relic regions. -/
theorem relicPart_extend (U : Config N C.size) (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) :
    (T.extend (ℓ.step σ hLR) ρ φ R B e).relicPart (ℓ.step σ hLR) a hG U F p h = T.relicPart ℓ a hG U F p h :=
  rfl

/-- The terms of the operation at `U` minus their values at the trivial configuration, over a set of domains of one scale. -/
def _root_.CoreLean.WilsonLoop.RTermFamily.sumOver {j : ℕ} {hj : j ≤ C.k} (R : RTermFamily N (C.pi j hj)) (s : Finset (Finset (C.pi j hj).Idx))
    (U : Config N C.size) : ℂ :=
  ∑ X ∈ s, (R X (PairOn.ofCurrent a hG _ U) - R X (PairOn.ofCurrent a hG _ 1))

/-- **What a scale collected at the order `n + 1` gives** (Core, `def:collection`): the collected family over the points of `Λ_{n+1}^{∼-1}` and the
collected boundary terms, minus their values at the trivial configuration. -/
def _root_.CoreLean.WilsonLoop.RTermFamily.collectedAt {j : ℕ} {hj : j ≤ C.k} (R : RTermFamily N (C.pi j hj)) {m D : ℕ} (h : j + D = m) (hm : m ≤ C.k)
    {n' : ℕ} (ℓ' : Label C n') (U : Config N C.size) : ℂ :=
  ∑ z ∈ (C.cells m hm).pointsIn (ℓ'.innerΛ m hm),
      ((R.collectedInto h hm).sumIn a hG (ℓ'.Λ m) U z - (R.collectedInto h hm).sumIn a hG (ℓ'.Λ m) 1 z) +
    ∑ Xh ∈ (domains (C.pi m hm).num).filter fun Xh => ¬ Disjoint ((C.pi m hm).unionSites Xh) (ℓ'.Ω m),
      (R.collectedBoundaryInto ℓ' h hm Xh (PairOn.ofCurrent a hG _ U) - R.collectedBoundaryInto ℓ' h hm Xh (PairOn.ofCurrent a hG _ 1))

open Classical in
/-- The regrouping at the two configurations. -/
theorem _root_.CoreLean.WilsonLoop.RTermFamily.sumOver_collected {j : ℕ} {hj : j ≤ C.k} (R : RTermFamily N (C.pi j hj)) {m D : ℕ}
    (hw : R.width = 0 ∨ R.width ≤ 3 ∧ 2 ≤ D) (h : j + D = m) (hm : m ≤ C.k) {n' : ℕ} (ℓ' : Label C n') (hΛ : ℓ'.Λ m ⊆ ℓ'.innerΛ j hj) (U : Config N C.size) :
    R.sumOver a hG ((domains (C.pi j hj).num).filter fun X => (C.pi j hj).unionSites X ⊆ ℓ'.innerΛ j hj ∧
        ¬ Disjoint ((C.pi (j + D) (h.trans_le hm)).unionSites (C.contractIter j D (h.trans_le hm) X)) (ℓ'.Ω (j + D))) U = R.collectedAt a hG h hm ℓ' U := by
  subst h
  unfold RTermFamily.sumOver RTermFamily.collectedAt
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, R.sum_collected_eq ℓ' hw hm hΛ a hG U, R.sum_collected_eq ℓ' hw hm hΛ a hG 1]
  exact add_sub_add_comm _ _ _ _

open Classical in
/-- **The terms of the operation of the old scales** (Core, the proof of `thm:step-density`): the part `𝐑_n` of the old term is the part of `𝐑_{n+1}` at the
scales `j ≤ n`, and for every scale with `m_j = n + 1` the collected family and the collected boundary terms. -/
theorem rPart_extend (hcol : T.IsCollection ℓ ρ) (hsep : ℓ.IsNested) (hw : ∀ j : Fin n, (T.R (j + 1) (ℓ.succ_le_k j)).width ≤ 3) (U : Config N C.size) :
    T.rPart ℓ a hG U = ∑ j : Fin n, (T.R (j + 1) (ℓ.succ_le_k j)).sumOver a hG
        ((T.extend (ℓ.step σ hLR) ρ φ R B e).rDomains (ℓ.step σ hLR) j.castSucc) U +
      ∑ j : Fin n, if h : (j + 1 : ℕ) + ρ.depth C (j + 1) = n + 1 then (T.R (j + 1) (ℓ.succ_le_k j)).collectedAt a hG h hk (ℓ.step σ hLR) U else 0 := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hne : (j : ℕ) + 1 ≠ n + 1 := by have := j.isLt; omega
  have hj := ℓ.succ_le_k j
  have hi : (ℓ.step σ hLR).innerΛ (j + 1) hj = ℓ.innerΛ (j + 1) hj := Label.step_innerΛ_of_ne σ hLR hj hne
  -- the collected domains of the two labels
  have h1 : ∀ X, ℓ.IsCollected ρ (j + 1) hj X → (ℓ.step σ hLR).IsCollected ρ (j + 1) hj X := by
    rintro X ⟨h, hX⟩
    refine ⟨h.trans (Nat.le_succ n), fun hd => hX ?_⟩
    rwa [Label.step_Ω_of_ne σ hLR (by omega)] at hd
  have h2 : ∀ X, (ℓ.step σ hLR).IsCollected ρ (j + 1) hj X → ¬ ℓ.IsCollected ρ (j + 1) hj X → (j + 1 : ℕ) + ρ.depth C (j + 1) = n + 1 := by
    rintro X ⟨h, hX⟩ hn
    by_contra hc
    have hle : ρ.collectScale C (j + 1) ≤ n := by
      have h' : (j + 1 : ℕ) + ρ.depth C (j + 1) ≤ n + 1 := h
      change (j + 1 : ℕ) + ρ.depth C (j + 1) ≤ n
      omega
    refine hn ⟨hle, fun hd => hX ?_⟩
    rwa [Label.step_Ω_of_ne σ hLR (by omega)]
  have hold : T.rDomains ℓ j = (domains (C.pi (j + 1) hj).num).filter fun X =>
      (C.pi (j + 1) hj).unionSites X ⊆ ℓ.innerΛ (j + 1) hj ∧ ¬ ℓ.IsCollected ρ (j + 1) hj X := TermAction.rDomains_eq hcol j
  have hnew : (T.extend (ℓ.step σ hLR) ρ φ R B e).rDomains (ℓ.step σ hLR) j.castSucc = (domains (C.pi (j + 1) hj).num).filter fun X =>
      (C.pi (j + 1) hj).unionSites X ⊆ ℓ.innerΛ (j + 1) hj ∧ ¬ (ℓ.step σ hLR).IsCollected ρ (j + 1) hj X := by
    ext X
    constructor
    · intro hX
      obtain ⟨a1, a2, a3⟩ := mem_filter.1 hX
      exact mem_filter.2 ⟨a1, hi ▸ a2, a3⟩
    · intro hX
      obtain ⟨a1, a2, a3⟩ := mem_filter.1 hX
      exact mem_filter.2 ⟨a1, hi.symm ▸ a2, a3⟩
  change (T.R (j + 1) hj).sumOver a hG (T.rDomains ℓ j) U = _
  rw [hold, hnew]
  by_cases h : (j + 1 : ℕ) + ρ.depth C (j + 1) = n + 1
  · have hΛ : (ℓ.step σ hLR).Λ (n + 1) ⊆ (ℓ.step σ hLR).innerΛ (j + 1) hj := by
      rw [hi]
      exact ((ℓ.step σ hLR).Λ_subset_Ω _).trans (((ℓ.step σ hLR).toDomainSeq.Ω_anti (by omega)).trans
        (Label.step_Ω_succ_subset_innerΛ hsep σ hLR (j := j + 1) (by omega)))
    rw [dite_eq_left h, ← RTermFamily.sumOver_collected a hG (T.R (j + 1) hj) (Or.inr ⟨hw j, ρ.two_le_depth (j + 1)⟩) h hk (ℓ.step σ hLR) hΛ U]
    unfold RTermFamily.sumOver
    have hcoll (X) : (ℓ.step σ hLR).IsCollected ρ (j + 1) hj X ↔
        ¬ Disjoint ((C.pi (j + 1 + ρ.depth C (j + 1)) (h.trans_le hk)).unionSites
          (C.contractIter (j + 1) (ρ.depth C (j + 1)) (h.trans_le hk) X))
          ((ℓ.step σ hLR).Ω (j + 1 + ρ.depth C (j + 1))) :=
      ⟨fun hc ↦ by have := hc.2; rwa [Label.collectSites_eq_contractIter _ _ h.le X] at this,
        fun hc ↦ ⟨h.le, by rwa [Label.collectSites_eq_contractIter _ _ h.le X]⟩⟩
    rw [← sum_union]
    · refine sum_congr ?_ fun _ _ => rfl
      ext X
      rw [mem_union, mem_filter, mem_filter, mem_filter, hi]
      have hcX := hcoll X
      have hno : ¬ ℓ.IsCollected ρ (j + 1) hj X := Label.not_isCollected_of_lt (by change n < (j + 1 : ℕ) + ρ.depth C (j + 1); omega)
      rw [← hcX]
      tauto
    · refine disjoint_left.2 fun X hX hX' =>
        (mem_filter.1 hX).2.2 ((hcoll X).2 (mem_filter.1 hX').2.2)
  · rw [dite_eq_right h, add_zero]
    refine congrArg (fun s => (T.R (j + 1) hj).sumOver a hG s U) (filter_congr fun X _ => and_congr_right fun _ => not_congr ⟨h1 X, fun hc => ?_⟩)
    by_contra hn
    exact h (h2 X hc hn)

end TermAction

end CoreLean.WilsonLoop

end
