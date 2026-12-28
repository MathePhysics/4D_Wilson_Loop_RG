module

public import CoreLean.ParamLocD
public import CoreLean.ParamLocK
public import CoreLean.ParamLocN
public import CoreLean.ParamLocO

@[expose] public section

/-!
# `prop:parameter-field`(iv): the gradient of a triple is local

For two pairs whose configurations agree on the bonds of a component `C` (with `LocGeom`), whose triples have
block-diagonal `H` with equal `C`-blocks, and whose compressed currents have equal `C`-parts, the `C`-parts of the
gradients formed with the canonical linearising steps agree at arguments with equal `C`-parts in the open ball
(`gradP_local`): the variations of the potentials along the single forms at the bonds of `Z ∩ C` agree by
`pot_var_local`, its inputs being the locality of the linearising steps (`tripleDcan_local` for `C` and for its
complement), of the quadratic rows, of the Hessian pairing, of `𝖵₀` (`retainedTripleSet_cubic_congr` on `Z ∩ C`), and
of the current.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SequenceOperators ConcretePairing PairConcrete
  MultiscaleAverages Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {hG : G.LieInput} {Z : Set (Tor (ellT S.L S.mT))}
  {q₀ : E} {V V' : E → Config N (SequenceAverages.N0 S)}
  {s s' : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
  {op op' : E → RetainedTripleSetOperators hG Z}
  {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}
  {D D' : E × retainedTripleFineSpace hG Z → (retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ)}

/-- The remainder hypotheses of `tripleDcan_local` for the complement, at one pair. -/
theorem remainder_compl {C : Set Torus} (hg : LocGeom (S := S) Z C)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (W : Cfg) :
    (∀ Y Y' : Forms, formP Cᶜ Y = formP Cᶜ Y' →
      rowP Z Cᶜ (retainedTripleSetRemainder Z W Y') = rowP Z Cᶜ (retainedTripleSetRemainder Z W Y)) ∧
    (∀ Y Y' : Forms, formQ Cᶜ Y = formQ Cᶜ Y' →
      rowQ Z Cᶜ (retainedTripleSetRemainder Z W Y) = rowQ Z Cᶜ (retainedTripleSetRemainder Z W Y')) := by
  refine ⟨fun Y Y' h => ?_, fun Y Y' h => ?_⟩
  · rw [formP_compl, formP_compl] at h
    rw [rowP_compl, rowP_compl]
    exact remainder_rowQ hn hRM hg.cubeQ W Y' Y h.symm
  · rw [formQ_compl, formQ_compl] at h
    rw [rowQ_compl, rowQ_compl]
    exact remainder_rowP hn hRM hg.cubeP W W (fun _ _ _ _ => rfl) Y' Y h.symm

/-- **The `C`-parts of the gradients of two pairs agree** at arguments with equal `C`-parts in the open ball. -/
theorem gradP_local {C : Set Torus} (hg : LocGeom (S := S) Z C)
    (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hFP' : RetainedTripleSetFixedPointsAtD hG Z q₀ V' s' op' β B θ γ c₄ κ κ' a₅ C₇ D')
    (hV : ∀ i x, S.ef x ∈ C → S.ef (x + unit _ i) ∈ C → V' q₀ i x = V q₀ i x)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (h2 : ∀ b : retainedTripleSetRows Z, ContDiffAt ℂ 2 (remMap S (fun _ => True) logUnit (V q₀) b.val) 0)
    (h2' : ∀ b : retainedTripleSetRows Z, ContDiffAt ℂ 2 (remMap S (fun _ => True) logUnit (V' q₀) b.val) 0)
    (hHb : ∀ ν, formP C ((op q₀).H ν).val = ((op q₀).H (rowP Z C ν)).val)
    (hHb' : ∀ ν, formP C ((op' q₀).H ν).val = ((op' q₀).H (rowP Z C ν)).val)
    (hHC : ∀ ν, ((op' q₀).H (rowP Z C ν)).val = ((op q₀).H (rowP Z C ν)).val)
    (hJ : formP C (retainedTripleCompress hG Z (retainedTripleSource (V q₀) (s q₀))).val =
      formP C (retainedTripleCompress hG Z (retainedTripleSource (V' q₀) (s' q₀))).val)
    (X X' : retainedTripleFineSpace hG Z) (hXX : formP C X.val = formP C X'.val)
    (hu : u[X.val] < retainedLinearisingRadius S.L c₄ κ κ' B)
    (hu' : u[X'.val] < retainedLinearisingRadius S.L c₄ κ κ' B) :
    formP C (retainedTripleSetGradient hG Z (V' q₀) (retainedTripleSource (V' q₀) (s' q₀)) (op' q₀)
        (fun Y => tripleDcan hG Z (V' q₀) (op' q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
          (retainedTripleCompress hG Z Y)) X').val =
      formP C (retainedTripleSetGradient hG Z (V q₀) (retainedTripleSource (V q₀) (s q₀)) (op q₀)
        (fun Y => tripleDcan hG Z (V q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
          (retainedTripleCompress hG Z Y)) X).val := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  set J := retainedTripleSource (V q₀) (s q₀)
  set J' := retainedTripleSource (V' q₀) (s' q₀)
  set Dc := fun Y => tripleDcan hG Z (V q₀) (op q₀) a₃ (retainedTripleCompress hG Z Y)
  set Dc' := fun Y => tripleDcan hG Z (V' q₀) (op' q₀) a₃ (retainedTripleCompress hG Z Y)
  have hcs : ∀ A : retainedTripleFineSpace hG Z, retainedTripleCompress hG Z A.val = A :=
    retainedTripleCompress_self hG Z
  have hDc : AnalyticAt ℂ Dc X.val := dcan_analyticAt hFP (by rw [hcs]; exact hu)
  have hDc' : AnalyticAt ℂ Dc' X'.val := dcan_analyticAt hFP' (by rw [hcs]; exact hu')
  -- the locality of the linearising steps
  have hHbQ : ∀ (o : RetainedTripleSetOperators hG Z), (∀ ν, formP C (o.H ν).val = (o.H (rowP Z C ν)).val) →
      ∀ ν, formP Cᶜ (o.H ν).val = (o.H (rowP Z Cᶜ ν)).val := fun o h ν => by
    rw [formP_compl, rowP_compl]; exact lift_formQ o.H h ν
  obtain ⟨hRP1, hRQ1⟩ := remainder_compl (Z := Z) hg hn hRM (V q₀)
  obtain ⟨hRP2, hRQ2⟩ := remainder_compl (Z := Z) hg hn hRM (V' q₀)
  have hDQ : ∀ A A' : retainedTripleFineSpace hG Z, formQ C A.val = formQ C A'.val → u[A.val] ≤ a₃ →
      u[A'.val] ≤ a₃ → rowQ Z C (Dc A'.val) = rowQ Z C (Dc A.val) := fun A A' h hA hA' => by
    have := tripleDcan_local Cᶜ hFP hFP (hHbQ _ hHb) (hHbQ _ hHb) (fun _ => rfl) hRP1 hRQ1 A A'
      (by rw [formP_compl, formP_compl]; exact h) hA hA'
    simp only [Dc, hcs]
    rw [← rowP_compl, ← rowP_compl]; exact this
  have hDQ' : ∀ A A' : retainedTripleFineSpace hG Z, formQ C A.val = formQ C A'.val → u[A.val] ≤ a₃ →
      u[A'.val] ≤ a₃ → rowQ Z C (Dc' A'.val) = rowQ Z C (Dc' A.val) := fun A A' h hA hA' => by
    have := tripleDcan_local Cᶜ hFP' hFP' (hHbQ _ hHb') (hHbQ _ hHb') (fun _ => rfl) hRP2 hRQ2 A A'
      (by rw [formP_compl, formP_compl]; exact h) hA hA'
    simp only [Dc', hcs]
    rw [← rowP_compl, ← rowP_compl]; exact this
  have hDP : ∀ A A' : retainedTripleFineSpace hG Z, formP C A.val = formP C A'.val → u[A.val] ≤ a₃ →
      u[A'.val] ≤ a₃ → rowP Z C (Dc A.val) = rowP Z C (Dc' A'.val) := fun A A' h hA hA' => by
    have := tripleDcan_local C hFP hFP' hHb hHb' hHC
      (fun Y Y' hY => remainder_rowP hn hRM hg.cubeP (V q₀) (V' q₀) hV Y Y' hY)
      (fun Y Y' hY => remainder_rowQ hn hRM hg.cubeQ (V' q₀) Y Y' hY) A A' h hA hA'
    simp only [Dc, Dc', hcs]
    exact this.symm
  -- the Hessian pairing, `𝖵₀`, and the current
  have hHess : ∀ A Bf : Forms, (∀ μ x, A μ x ≠ 0 → S.ef x ∈ Z ∧ S.ef x ∈ C) →
      pair1 (aC S) A (hessOp (aC S) hG (V q₀) Bf) = pair1 (aC S) A (hessOp (aC S) hG (V' q₀) Bf) :=
    fun A Bf hA => by
      rw [← pairForm1_apply, ← pairForm1_apply]
      exact pair_hess_congr hG (V q₀) (V' q₀) A Bf Bf (R₁ := {x | S.ef x ∈ Z ∧ S.ef x ∈ C}) hA
        (fun x hx => hg.near (V q₀) (V' q₀) hV x hx) (fun _ _ _ _ _ => rfl)
  have hV0 : ∀ A : Forms, A ∈ retainedTripleFineSpace hG (Z ∩ C) →
      V0 (aC S) hG (V q₀) A = V0 (aC S) hG (V' q₀) A := fun A hA =>
    retainedTripleSet_cubic_congr hG (Z := Z ∩ C) (Y := {y | y ∈ Set.range S.ef → y ∈ C})
      (fun x hx y hy ⟨z, hz⟩ => hz ▸ hg.encP x hx z (hz ▸ hy)) (V q₀) (V' q₀)
      (fun i x hx => (hV i x (hx.1 ⟨x, rfl⟩) (hx.2 ⟨_, rfl⟩)).symm) ⟨A, hA⟩
  -- the variations along the single forms
  refine grad_formP_of_var hG (V q₀) (V' q₀) J J' (op q₀) (op' q₀) Dc Dc' X X' hDc hDc' ?_
  intro μ z W hz hzb hW
  set e : retainedTripleFineSpace hG Z := ⟨single1 μ z W, single1_mem_space hG Z hzb hW⟩
  have hcont : ∀ Y : retainedTripleFineSpace hG Z, u[Y.val] < a₃ →
      ∀ᶠ t : ℂ in 𝓝 0, u[(Y + t • e).val] < a₃ := fun Y hY => by
    have hc : Continuous fun t : ℂ => u[(Y + t • e).val] :=
      (continuous_landauValueNorm (fun _ => 1) (-1)).comp
        (continuous_subtype_val.comp (continuous_const.add (continuous_id.smul continuous_const)))
    have h0 : u[(Y + (0 : ℂ) • e).val] < a₃ := by rw [zero_smul, add_zero]; exact hY
    exact hc.continuousAt.eventually (gt_mem_nhds h0)
  filter_upwards [hcont X hu, hcont X' hu'] with t ht ht'
  have heQ : formQ C e.val = 0 := by
    funext ν x
    show formQ C (single1 μ z W) ν x = 0
    by_cases hx : S.ef x ∈ C
    · simp [formQ, hx]
    · have hxz : x ≠ z := fun h => hx (h ▸ hz)
      simp only [formQ, hx, ite_false]
      exact single1_ne hxz W
  have hQ1 : ∀ Y : retainedTripleFineSpace hG Z, formQ C (Y + t • e).val = formQ C Y.val := fun Y => by
    rw [Submodule.coe_add, Submodule.coe_smul, formQ_add]
    have : formQ C (t • e.val) = t • formQ C e.val := by
      funext ν x; by_cases h : S.ef x ∈ C <;> simp [formQ, h]
    rw [this, heQ, smul_zero, add_zero]
  have hP1 : formP C (X + t • e).val = formP C (X' + t • e).val := by
    rw [Submodule.coe_add, Submodule.coe_add, formP_add, formP_add, hXX]
  have hX₀ : u[X.val] ≤ a₃ := hu.le
  have hX₀' : u[X'.val] ≤ a₃ := hu'.le
  have hvar := pot_var_local hG (V q₀) (V' q₀) J J' (op q₀) (op' q₀) Dc Dc'
    (lift_formP hG (op q₀) hHb) (lift_formP hG (op' q₀) hHb') (lift_rowP_congr hG (op q₀) (op' q₀) hHC)
    hg.sep hg.zc (pair_lift_J hG (op q₀) hHb J J' hJ) hHess hV0 X (X + t • e) X' (X' + t • e)
    (hQ1 X) (hQ1 X') hXX hP1
    (hDQ X (X + t • e) (hQ1 X).symm hX₀ ht.le) (hDQ' X' (X' + t • e) (hQ1 X').symm hX₀' ht'.le)
    (hDP X X' hXX hX₀ hX₀') (hDP _ _ hP1 ht.le ht'.le)
    (quadRows_rowQ_congr hn hRM hg.cubeQ (V q₀) h2 _ _ (hQ1 X))
    (quadRows_rowQ_congr hn hRM hg.cubeQ (V' q₀) h2' _ _ (hQ1 X'))
    (quadRows_rowP_congr hn hRM hg.cubeP (V q₀) (V' q₀) hV h2' _ _ hXX)
    (quadRows_rowP_congr hn hRM hg.cubeP (V q₀) (V' q₀) hV h2' _ _ hP1)
  have e1 : (X + t • e).val = X.val + t • single1 μ z W := rfl
  have e2 : (X' + t • e).val = X'.val + t • single1 μ z W := rfl
  rw [e1, e2] at hvar
  exact hvar

end WalkFamilies
end CoreLean
