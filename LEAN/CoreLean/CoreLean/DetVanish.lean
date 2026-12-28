module

public import CoreLean.GD14
public import CoreLean.VW4d1
public import CoreLean.WalkConn
public import CoreLean.DetBound

@[expose] public section

/-!
# `lem:determinant-polymers`(i): `E^d(X) = 0` unless `X` is a polymer which contains a cube of `Λ`

A term of `𝓛_b(s)` which contributes to the diagonal entry at `b` has the first end of `b` in the enlarged first cube
of its walk, by (W1), so that the cell `k_b` meets `X⁺(ω)`; if its parameter `s_ι` does not vanish for `s = t1_σ`,
every cell which meets `X⁺(ω)` is `k_b` or a cell of `σ` (`cellsP_sub`), and these cells are joined to `k_b` through
such cells (`walk_cells_reach`). So for a cell `Δ` of `X` which is not joined to `k_b` inside `X`, no contributing term
depends on `s(Δ)`: `l_b(t1_σ) = l_b((t with t(Δ) = 0)1_σ)` (`fbS_update`), and `l_{b,σ} = 0` by the last statement of
`lem:parameter-expansion` (`term_eq_zero`). If `X` is not connected, such a cell exists for every `b`; if `X` contains
no cube of `Λ`, no bond of `S` has `k_b ⊆ X`.
-/

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ParamWalks JacReal JacZ ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "E" => (SequenceIndex.LBond S → Mat)

variable {m n : ℕ} (hmn : m + n ≤ S.mT + S.k)

/-- **A polymer** of the grid: a nonempty set of cells any two of which are joined by steps `± a` in one coordinate
through cells of the set (`def:localisation`(i), `def:polymers`). -/
def IsPolymerC (a : ℝ) (X : Finset Torus) : Prop :=
  X.Nonempty ∧ ∀ c ∈ X, ∀ c' ∈ X, Relation.ReflTransGen (StepIn (ellT S.L S.mT) a (X : Set Torus)) c c'

omit [NeZero N] in
/-- The parameters `t1_σ` and `(t with t(Δ) = 0)1_σ` agree off the cell of `Δ`, and the second vanishes there. -/
lemma extP_update (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) (t : Pb hmn b → ℂ) (Δ : Pb hmn b) :
    (∀ c, c ≠ Δ.1 → extP hmn b (restrP σ (Function.update t Δ 0)) c = extP hmn b (restrP σ t) c) ∧
      extP hmn b (restrP σ (Function.update t Δ 0)) Δ.1 = 0 := by
  refine ⟨fun c hc => ?_, ?_⟩
  · unfold extP restrP
    by_cases h : c ∈ sig0 hmn b
    · have hne : (⟨c, h⟩ : Pb hmn b) ≠ Δ := fun he => hc (congrArg Subtype.val he)
      simp only [h, ↓reduceDIte, Function.update_of_ne hne]
      congr
    · simp only [h, ↓reduceDIte]
  · unfold extP restrP
    simp only [Δ.2, ↓reduceDIte, Subtype.coe_eta, Function.update_self, ite_self]

/-- **`l_b(t1_σ)` does not depend on `t(Δ)` for a cell `Δ` of `X` which is not joined to `k_b` inside `X`.** -/
theorem fbS_updateW (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) {κp : ℝ} (hκ : 0 ≤ κp) (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m) {X : Finset Torus}
    (b : SequenceIndex.LBond S) (hb : kb m n b ∈ X) {Φ : Quad S N}
    {W : Set Fine} (hW : ∀ ω₁ : RWalk hD RW, Xplus n ω₁ ⊆ ⋃ c ∈ X, cell (piSide (S := S) m n) c → ω₁.X ⊆ W)
    (hΦ : Admissible hD RW 𝔔 W Φ)
    (Δ : Pb hmn b) (hΔX : Δ.1 ∈ X)
    (hΔ : ¬ Relation.ReflTransGen (StepIn (ellT S.L S.mT) (piSide (S := S) m n) (X : Set Torus)) (kb m n b) Δ.1)
    (t : Pb hmn b → ℂ) (ht : ∀ i, ‖t i‖ ≤ Real.exp κp) :
    fbS hG hmn ω K b (sigX hmn X b) Φ t = fbS hG hmn ω K b (sigX hmn X b) Φ (Function.update t Δ 0) := by
  have dk := dataKind_isBlockNorm (N := N) S hRM
  have dks := dataKind_isSeminormKind (N := N) (S := S)
  set σ := sigX hmn X b
  have hY := Ysig_sub hmn b hb (X := X)
  have ht' : ∀ i, ‖Function.update t Δ 0 i‖ ≤ Real.exp κp := fun i => by
    by_cases h : i = Δ
    · subst h; rw [Function.update_self, norm_zero]; exact (Real.exp_pos _).le
    · rw [Function.update_of_ne h]; exact ht i
  -- the series converge at both parameters
  have hsum : ∀ u : Pb hmn b → ℂ, (∀ i, ‖u i‖ ≤ Real.exp κp) → ∀ f : E,
      Summable fun ι => cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b)))
        (extP hmn b (restrP σ u)) (ω ι) • K ι Φ f := fun u hu f =>
    (cparam_block_bound_on hsep hK dk dk dks dks hδ
      (fun ι y y' => coef_bound hmn h4L hMw hn b σ u hκ hδ hδM hu (ω ι) y y')
      (fun ι h => hΦ.mono (X_sub_Ysig_W hmn b σ u (ω ι) h hY hW)) (X := Set.univ)
      (fun _ _ => Set.subset_univ _) (fun _ _ => Set.subset_univ _)).1 f
  -- the entries at `b` agree termwise
  have hentry : ∀ f : E, Lfun hmn ω K b (extP hmn b (restrP σ t)) Φ f b =
      Lfun hmn ω K b (extP hmn b (restrP σ (Function.update t Δ 0))) Φ f b := by
    intro f
    unfold Lfun
    rw [Pi.tsum_apply (hsum t ht f), Pi.tsum_apply (hsum _ ht' f)]
    refine tsum_congr fun ι => ?_
    obtain ⟨hext, hext0⟩ := extP_update hmn b σ t Δ
    simp only [Pi.smul_apply]
    by_cases hΔc : Δ.1 ∈ cellsP hmn (cell (piSide (S := S) m n) (kb m n b)) (ω ι)
    · have hz : cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b)))
          (extP hmn b (restrP σ (Function.update t Δ 0))) (ω ι) = 0 := prod_eq_zero hΔc hext0
      rw [hz, zero_smul]
      by_cases h0 : cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b)))
          (extP hmn b (restrP σ t)) (ω ι) = 0
      · rw [h0, zero_smul]
      -- the term does not contribute to the entry at `b`
      have hadm := hΦ.mono (X_sub_Ysig_W hmn b σ t (ω ι) h0 hY hW)
      suffices hKb : K ι Φ f b = 0 by rw [hKb, smul_zero]
      by_contra hKb
      have hyin : (layerInitialCenter b).1 ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4) := by
        by_contra hy
        have h1 := hK.vanishes_first ι Φ hadm f (layerInitialCenter b) hy
        have h2 := le_dataKind_blk (N := N) S Φ.U (K ι Φ f) (c := b) rfl
        rw [h1] at h2
        exact hKb (norm_le_zero_iff.1 h2)
      rw [layerInitialCenter_val S hRM] at hyin
      have hXb : S.ef (cm b) ∈ Xplus n (ω ι) :=
        X_sub_Xplus n (ω ι) (enl4_sub_X (ω ι) (ω ι).first_mem hyin)
      have hkb : kb m n b ∈ walkCells (piSide (S := S) m n) n (ω ι) :=
        ⟨(kb_spec m n b).1, _, (kb_spec m n b).2, hXb⟩
      have hΔw : Δ.1 ∈ walkCells (piSide (S := S) m n) n (ω ι) := by
        obtain ⟨hpar, y, hy1, hy2⟩ := mem_cellsP.1 hΔc
        exact ⟨hpar.1, y, hy2, hy1⟩
      have hK₀ : ∃ K₀ : ℕ, ellT S.L S.mT = K₀ * piSide (S := S) m n :=
        ⟨_, RetainedSmallField.ellT_eq_gridSide S hmn⟩
      obtain ⟨K₀, hK₀⟩ := hK₀
      have hreach := walk_cells_reach (piSide_pos m n) hK₀ n (ω ι) hkb hΔw
      -- the cells which meet `X⁺(ω)` lie in `X`
      have hsub : walkCells (piSide (S := S) m n) n (ω ι) ⊆ (X : Set Torus) := by
        rintro c ⟨hcL, y, hy1, hy2⟩
        by_cases hck : c = kb m n b
        · rw [hck]; exact hb
        · have hcP : c ∈ cellsP hmn (cell (piSide (S := S) m n) (kb m n b)) (ω ι) := by
            refine mem_cellsP.2 ⟨?_, y, hy2, hy1⟩
            rw [paramCubes_eq hmn b]
            exact ⟨hcL, hck⟩
          obtain ⟨hc0, hcσ⟩ := cellsP_sub hmn b σ t (ω ι) h0 hcP
          exact (Finset.mem_filter.1 hcσ).2
      exact hΔ (reach_mono hsub hreach)
    · have hcoef : cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b)))
          (extP hmn b (restrP σ (Function.update t Δ 0))) (ω ι) =
          cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b))) (extP hmn b (restrP σ t)) (ω ι) :=
        prod_congr rfl fun c hc => hext c fun he => hΔc (he ▸ hc)
      rw [hcoef]
  unfold fbS lb
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hentry]

/-- **`l_b(t1_σ)` does not depend on `t(Δ)`** (`fbS_updateW`), at a quadruple admissible on `X⁻`. -/
theorem fbS_update (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) {κp : ℝ} (hκ : 0 ≤ κp) (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m) {X : Finset Torus}
    (b : SequenceIndex.LBond S) (hb : kb m n b ∈ X) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 (Yminus (S := S) (S.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := S) m n) c)) Φ)
    (Δ : Pb hmn b) (hΔX : Δ.1 ∈ X)
    (hΔ : ¬ Relation.ReflTransGen (StepIn (ellT S.L S.mT) (piSide (S := S) m n) (X : Set Torus)) (kb m n b) Δ.1)
    (t : Pb hmn b → ℂ) (ht : ∀ i, ‖t i‖ ≤ Real.exp κp) :
    fbS hG hmn ω K b (sigX hmn X b) Φ t = fbS hG hmn ω K b (sigX hmn X b) Φ (Function.update t Δ 0) :=
  fbS_updateW hG hmn h4L hMw hn hsep hRM hK hδ hκ hδM b hb (fun _ h => X_sub_Yminus h) hΦ Δ hΔX hΔ t ht

include hG in
/-- **`lem:determinant-polymers`(i)**: `E^d(X) = 0` unless `X` is a polymer which contains a cube of `Λ`, at every
quadruple admissible on `X⁻`. -/
theorem Ed_eq_zeroW (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) {κ₁ : ℝ} (hκ : 1 ≤ κ₁) (hδM : 2 ^ 14 * (κ₁ + 1) ≤ δ * (S.L : ℝ) ^ m)
    (Sset : Finset (SequenceIndex.LBond S)) (Λ : Set Torus) (hΛ : ∀ b ∈ Sset, kb m n b ∈ Λ) {X : Finset Torus}
    (hX : ∀ c ∈ X, c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) {Φ : Quad S N}
    {W : Set Fine} (hW : ∀ ω₁ : RWalk hD RW, Xplus n ω₁ ⊆ ⋃ c ∈ X, cell (piSide (S := S) m n) c → ω₁.X ⊆ W)
    (hΦ : Admissible hD RW 𝔔 W Φ)
    (hnot : ¬ (IsPolymerC (S := S) (piSide (S := S) m n) X ∧ ∃ c ∈ X, c ∈ Λ)) :
    Ed hG hmn ω K Sset X Φ = 0 := by
  unfold Ed
  rw [Finset.sum_eq_zero, mul_zero]
  intro b hb
  obtain ⟨hbS, hbX⟩ := Finset.mem_filter.1 hb
  have hκp : 0 ≤ κ₁ + 1 := by linarith
  have hlt : Real.exp κ₁ < Real.exp (κ₁ + 1) := Real.exp_lt_exp.2 (by linarith)
  -- a cell of `X` which is not joined to `k_b` inside `X`
  obtain ⟨Δ, hΔX, hΔ⟩ : ∃ Δ ∈ X, ¬ Relation.ReflTransGen
      (StepIn (ellT S.L S.mT) (piSide (S := S) m n) (X : Set Torus)) (kb m n b) Δ := by
    by_contra hall
    push Not at hall
    exact hnot ⟨⟨⟨_, hbX⟩, fun c hc c' hc' =>
      Relation.ReflTransGen.trans (reach_symm (hall c hc)) (hall c' hc')⟩, ⟨_, hbX, hΛ b hbS⟩⟩
  have hΔk : Δ ≠ kb m n b := fun h => hΔ (h ▸ Relation.ReflTransGen.refl)
  have hΔ0 : Δ ∈ sig0 hmn b := by
    simp only [sig0, Finset.mem_erase, Set.Finite.mem_toFinset]
    exact ⟨hΔk, hX Δ hΔX⟩
  have hΔσ : (⟨Δ, hΔ0⟩ : Pb hmn b) ∈ sigX hmn X b := Finset.mem_filter.2 ⟨Finset.mem_univ _, hΔX⟩
  refine term_eq_zero (Finset.univ : Finset (Pb hmn b)).toList (fun i _ => by simp)
    (R := Real.exp κ₁) (by have := Real.add_one_le_exp κ₁; linarith) (fbS hG hmn ω K b (sigX hmn X b) Φ) (fun p hp => ?_) hΔσ
    (fun p hp _ => ?_)
  · exact fbS_analyticAtW hG hmn h4L hMw hn hRM hK hδ b _ hκp hδM (Ysig_sub hmn b hbX) hW hΦ
      (fun i => (hp i).trans_lt hlt)
  · exact fbS_updateW hG hmn h4L hMw hn hsep hRM hK hδ hκp hδM b hbX hW hΦ ⟨Δ, hΔ0⟩ hΔX hΔ p
      (fun i => (hp i).trans hlt.le)

include hG in
/-- **`lem:determinant-polymers`(i)** at a quadruple admissible on `X⁻` (`Ed_eq_zeroW`). -/
theorem Ed_eq_zero (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) {κ₁ : ℝ} (hκ : 1 ≤ κ₁) (hδM : 2 ^ 14 * (κ₁ + 1) ≤ δ * (S.L : ℝ) ^ m)
    (Sset : Finset (SequenceIndex.LBond S)) (Λ : Set Torus) (hΛ : ∀ b ∈ Sset, kb m n b ∈ Λ) {X : Finset Torus}
    (hX : ∀ c ∈ X, c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 (Yminus (S := S) (S.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := S) m n) c)) Φ)
    (hnot : ¬ (IsPolymerC (S := S) (piSide (S := S) m n) X ∧ ∃ c ∈ X, c ∈ Λ)) :
    Ed hG hmn ω K Sset X Φ = 0 :=
  Ed_eq_zeroW hG hmn h4L hMw hn hsep hRM hK hδ hκ hδM Sset Λ hΛ hX (fun _ h => X_sub_Yminus h) hΦ hnot

end WalkFamilies

end CoreLean
