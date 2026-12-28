module

public import CoreLean.CubeField3
public import CoreLean.LADivRestrict
public import CoreLean.LAHolderMap
public import CoreLean.LASupMap

@[expose] public section

/-! # The forms of the second entry under a grid map

BALABAN_CORE.tex, proof of `prop:activity-locality`, "The pairs": the conditions of `def:pair-space` are "bounds ... of
the forms of Definition `def:local-divergence-form`; the grid map carries ... the forms, the norms, and the moduli".
Let `X`, `X'` be unions of cubes of a side `(2h + 1)a₀` whose fine sites correspond under `τ`, with those of `X` in `X̂`.
If `𝐉 = D^*_UK + D_Uψ + p` at the interior bonds of `X` with the bounds of the size `γ` at scale `j`, then for
configurations and forms agreeing at the corresponding bonds, plaquettes, and sites the same holds on `X'`
(`DivergenceFormsOn.map`): the values in `𝔤^c` are read at corresponding places; `D^*_UK` at an interior bond `(x, μ)`
reads `K` and `U` at `x` and at `x − e_ν`, `D_Uψ` reads `ψ` at `x` and `x + e_μ` and `U` at the bond, all of them in
the fine sites of `X` (`Ds2_map`, `D0_map`); the suprema are `LASupMap`, the Hölder numbers `holderOn_map`.
* `Ds2_map`, `D0_map`, `squareOffsets_range`, `DivergenceFormsOn.map`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal Transports RetainedSmallField LatticePaths
  SequenceOperators

variable {N : ℕ} {T T' : SeqDom} {n : ℕ} {X₀ : Set (Site (SequenceAverages.N0 T))} (τ : GridMap T T' n X₀)
  (hN : 7 ≤ SequenceAverages.N0 T) (hN' : 7 ≤ SequenceAverages.N0 T') {W : Set (Site (SequenceAverages.N0 T))}
  (hW : W ⊆ X₀)

include hN hN' hW in
/-- **`D^*_UK` at an interior bond of `W` and at its image.** -/
lemma Ds2_map (a : ℂ) {U : Config N (SequenceAverages.N0 T)} {U' : Config N (SequenceAverages.N0 T')}
    (hU : ∀ μ y, y ∈ bondsOf W μ → U' (τ.σ μ) (τ.map y) = U μ y) {K : Form2 N (SequenceAverages.N0 T)}
    {K' : Form2 N (SequenceAverages.N0 T')} (hK : ∀ μ ν y, y ∈ W → K' (τ.σ μ) (τ.σ ν) (τ.map y) = K μ ν y) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 T)} (hx : IsInteriorBond T W μ x) :
    Ds2 a U' K' (τ.σ μ) (τ.map x) = Ds2 a U K μ x := by
  unfold Ds2
  refine (BoxAgree.sum_ne_perm' τ.σ μ _).trans (Finset.sum_congr rfl fun ν _ => ?_)
  split_ifs with hνμ
  · obtain ⟨-, hp⟩ := hx.2 ν hνμ
    -- the corners `x − e_ν` and `x` of the plaquette at `x − e_ν`
    have h0 : x - unit _ ν ∈ W := hp.1
    have h1 : x - unit _ ν + unit _ ν ∈ W := hp.2.2.1
    rw [sub_add_cancel] at h1
    have hN3 : 3 ≤ SequenceAverages.N0 T := by omega
    have hN3' : 3 ≤ SequenceAverages.N0 T' := by omega
    have hm : τ.map (x - unit _ ν) = τ.map x - unit _ (τ.σ ν) := by
      have := τ.map_add_unit hN3 hN3' ν (hW h0) (by rw [sub_add_cancel]; exact hW h1)
      rw [sub_add_cancel] at this
      rw [this, add_sub_cancel_right]
    unfold Dbw
    simp only [Config.val, Bool.false_eq_true, ite_false]
    rw [← hm, hU ν _ ⟨h0, by rw [sub_add_cancel]; exact h1⟩, hK ν μ _ h0, hK ν μ _ h1]
  · rfl

include hN hN' hW in
/-- **`D_Uψ` at a bond of `W` and at its image.** -/
lemma D0_map (a : ℂ) {U : Config N (SequenceAverages.N0 T)} {U' : Config N (SequenceAverages.N0 T')}
    (hU : ∀ μ y, y ∈ bondsOf W μ → U' (τ.σ μ) (τ.map y) = U μ y) {ψ : Form0 N (SequenceAverages.N0 T)}
    {ψ' : Form0 N (SequenceAverages.N0 T')} (hψ : ∀ y, y ∈ W → ψ' (τ.map y) = ψ y) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 T)} (hx : x ∈ bondsOf W μ) :
    D0 a U' ψ' (τ.σ μ) (τ.map x) = D0 a U ψ μ x := by
  have hN3 : 3 ≤ SequenceAverages.N0 T := by omega
  have hN3' : 3 ≤ SequenceAverages.N0 T' := by omega
  show Dfw a U' (τ.σ μ) ψ' (τ.map x) = Dfw a U μ ψ x
  unfold Dfw
  rw [← τ.map_add_unit hN3 hN3' μ (hW hx.1) (hW hx.2), hU μ x hx, hψ _ hx.1, hψ _ hx.2]

/-- The least and the greatest coordinates of a set of offsets and of the set of the permuted offsets. -/
lemma offsets_perm (σ : Equiv.Perm (Fin 4)) {O O' : Finset (Fin 4 → ℤ)} (h : O' = O.image fun o => o ∘ σ.symm)
    (hO : O.Nonempty) (hO' : O'.Nonempty) (ν : Fin 4) :
    O'.inf' hO' (fun o => o (σ ν)) = O.inf' hO (fun o => o ν) ∧
      O'.sup' hO' (fun o => o (σ ν)) = O.sup' hO (fun o => o ν) := by
  subst h
  constructor
  · rw [Finset.inf'_image]
    exact Finset.inf'_congr _ rfl fun o _ => congrArg o (σ.symm_apply_apply ν)
  · rw [Finset.sup'_image]
    exact Finset.sup'_congr _ rfl fun o _ => congrArg o (σ.symm_apply_apply ν)

/-- The corners of the square of the permuted directions are the permuted corners. -/
lemma squareOffsets_perm (σ : Equiv.Perm (Fin 4)) (μ ν : Fin 4) :
    squareOffsets (σ μ) (σ ν) = (squareOffsets μ ν).image fun o => o ∘ σ.symm := by
  have e : ∀ κ, (Pi.single κ (1 : ℤ) : Fin 4 → ℤ) ∘ σ.symm = Pi.single (σ κ) 1 := fun κ => single_comp_symm σ κ 1
  have e2 : (Pi.single μ (1 : ℤ) + Pi.single ν 1 : Fin 4 → ℤ) ∘ σ.symm = Pi.single (σ μ) 1 + Pi.single (σ ν) 1 := by
    rw [← e μ, ← e ν]; rfl
  unfold squareOffsets
  rw [Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_singleton, e2, e, e]
  rfl

/-- **The forms of a second entry are carried by a grid map** (see the module documentation). -/
theorem DivergenceFormsOn.map {GG : GaugeGroup N} (hG : GG.LieInput) (βd : ℝ) (hLL : T'.L = T.L) (hk : T'.k = T.k)
    (ha : PairConcrete.aC T' = PairConcrete.aC T) {h : ℕ} {C : Set (Tor (ellT T.L T.mT))}
    {C' : Set (Tor (ellT T'.L T'.mT))}
    (hC : C ⊆ Lat (ellT T.L T.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T))
    (hC' : C' ⊆ Lat (ellT T'.L T'.mT) (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T'))
    (hFX : fineSet T (cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C) ⊆ X₀)
    (hFF : τ.map '' fineSet T (cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C) =
      fineSet T' (cubesOf T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T') C'))
    (j : ℕ) (hNj : 4 * (T.L ^ j + 2) < SequenceAverages.N0 T) (hNj' : 4 * (T.L ^ j + 2) < SequenceAverages.N0 T')
    (γ : ℝ) {U : Config N (SequenceAverages.N0 T)} {U' : Config N (SequenceAverages.N0 T')}
    (hU : ∀ μ y, y ∈ bondsOf (fineSet T (cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C)) μ →
      U' (τ.σ μ) (τ.map y) = U μ y)
    {J K ψ p} {J' K' ψ' p'}
    (hJ : ∀ μ y, IsInteriorBond T (fineSet T (cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C)) μ y →
      J' (τ.σ μ) (τ.map y) = J μ y)
    (hK : ∀ μ ν y, y ∈ fineSet T (cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C) →
      K' (τ.σ μ) (τ.σ ν) (τ.map y) = K μ ν y)
    (hψ : ∀ y, y ∈ fineSet T (cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C) → ψ' (τ.map y) = ψ y)
    (hp : ∀ μ y, IsInteriorBond T (fineSet T (cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C)) μ y →
      p' (τ.σ μ) (τ.map y) = p μ y)
    (hD : DivergenceFormsOn T hG βd (cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C) U j γ J K ψ p) :
    DivergenceFormsOn T' hG βd (cubesOf T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T') C') U' j γ J' K' ψ'
      p' := by
  set X := cubesOf T (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T) C with hX
  set X' := cubesOf T' (((2 * h + 1 : ℕ) : ℝ) * SequenceAverages.a0 T') C' with hX'
  have hN : 7 ≤ SequenceAverages.N0 T := by
    have := Nat.one_le_pow j T.L T.Lpos; omega
  have hN' : 7 ≤ SequenceAverages.N0 T' := by
    have := Nat.one_le_pow j T.L T.Lpos; omega
  have hN3 : 3 ≤ SequenceAverages.N0 T := by omega
  have hN3' : 3 ≤ SequenceAverages.N0 T' := by omega
  have hsp : sp T'.L T'.k j = sp T.L T.k j := by rw [hLL, hk]
  -- the preimages of the sites, plaquettes, and interior bonds of `X'`
  have pre : ∀ y ∈ fineSet T' X', ∃ x ∈ fineSet T X, τ.map x = y := fun y hy => by
    rw [← hFF] at hy; exact hy
  have hplaq : ∀ μ ν {x : Site (SequenceAverages.N0 T)}, x ∈ X₀ →
      (PlaqIn (fineSet T' X') (τ.σ μ) (τ.σ ν) (τ.map x) ↔ PlaqIn (fineSet T X) μ ν x) := fun μ ν x hx => by
    have := plaqIn_ofs_mapW_iff τ hN hN' hFX hx μ (c := 0) (by norm_num) μ ν
    simp only [Pi.single_zero, ofs_zero] at this
    rw [← hFF]; exact this
  have hint : ∀ μ {x : Site (SequenceAverages.N0 T)}, x ∈ X₀ →
      (IsInteriorBond T' (fineSet T' X') (τ.σ μ) (τ.map x) ↔ IsInteriorBond T (fineSet T X) μ x) := fun μ x hx => by
    rw [← hFF]; exact interior_mapW_iff τ hN hN' hFX hx μ
  have hUb : ∀ μ y, y ∈ fineSet T X → y + CoreLean.unit _ μ ∈ fineSet T X → U' (τ.σ μ) (τ.map y) = U μ y :=
    fun μ y h1 h2 => hU μ y ⟨h1, h2⟩
  -- the Hölder numbers
  have hH2 : holder2On T' X' j U' βd K' = holder2On T X j U βd K := by
    unfold holder2On
    exact holderOn_map τ hN3 hN3' hLL hC hC' hFX hFF (fun q : Fin 4 × Fin 4 => squareOffsets q.1 q.2)
      (fun q => squareOffsets_nonempty q.1 q.2) (fun q => by simp [squareOffsets])
      (fun q => CoreLean.RetainedSmallField.squareOffsets_range q.1 q.2) (fun q => q.1 ≠ q.2)
      (Equiv.prodCongr τ.σ τ.σ) (fun q => τ.σ.injective.ne_iff)
      (fun q ν => offsets_perm τ.σ (squareOffsets_perm τ.σ q.1 q.2) _ _ ν) j hNj hNj' hUb βd _ _
      fun q y hy => hK q.1 q.2 y hy
  have hH0 : holder0On T' X' j U' βd ψ' = holder0On T X j U βd ψ := by
    unfold holder0On
    have e : ∀ {S : SeqDom} {Y : Set (Tor (ellT S.L S.mT))},
        (fun (_ : Unit) (x x' : Site (SequenceAverages.N0 S)) => pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ Y) =
          fun _ x x' => True ∧ pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ Y := fun {S Y} => by
      funext _ x x'; simp
    rw [e, e]
    exact holderOn_map τ hN3 hN3' hLL hC hC' hFX hFF (fun _ : Unit => siteOffsets) (fun _ => siteOffsets_nonempty)
      (fun _ => by simp [siteOffsets]) (fun _ o ho κ => by simp [siteOffsets] at ho; subst ho; simp)
      (fun _ => True) (Equiv.refl _) (fun _ => Iff.rfl)
      (fun _ ν => offsets_perm τ.σ (by simp only [siteOffsets, Finset.image_singleton]; rfl) _ _ ν) j hNj hNj' hUb βd _ _ fun _ y hy => hψ y hy
  refine ⟨fun μ ν y hμν hy => ?_, fun y hy => ?_, fun μ y hy => ?_, fun μ y hy => ?_, ?_, ?_, ?_, ?_, ?_,
    fun μ ν y hμν hy => ?_⟩
  · obtain ⟨μ, rfl⟩ := τ.σ.surjective μ
    obtain ⟨ν, rfl⟩ := τ.σ.surjective ν
    obtain ⟨x, hx, rfl⟩ := pre y hy.1
    rw [hK μ ν x hx]
    exact hD.K_mem μ ν x (fun h => hμν (congrArg τ.σ h)) ((hplaq μ ν (hFX hx)).1 hy)
  · obtain ⟨x, hx, rfl⟩ := pre y hy
    rw [hψ x hx]
    exact hD.ψ_mem x hx
  · obtain ⟨μ, rfl⟩ := τ.σ.surjective μ
    obtain ⟨x, hx, rfl⟩ := pre y hy.1.1
    have hx' := (hint μ (hFX hx)).1 hy
    rw [hp μ x hx']
    exact hD.p_mem μ x hx'
  · obtain ⟨μ, rfl⟩ := τ.σ.surjective μ
    obtain ⟨x, hx, rfl⟩ := pre y hy.1.1
    have hx' := (hint μ (hFX hx)).1 hy
    rw [hJ μ x hx', hp μ x hx', ha, Ds2_map τ hN hN' hFX _ hU (fun μ ν y hy => hK μ ν y hy) hx',
      D0_map τ hN hN' hFX _ hU hψ hx'.1]
    exact hD.eq μ x hx'
  · rw [hsp, sup2On_map τ hN hN' hFX hFF fun μ ν y hy => hK μ ν y hy.1]; exact hD.K_sup
  · rw [hsp, hH2]; exact hD.K_holder
  · rw [hsp, sup0On_map τ hFF hψ]; exact hD.ψ_sup
  · rw [hsp, hH0]; exact hD.ψ_holder
  · rw [hsp, supInteriorOn_map τ hN hN' hFX hFF hp]; exact hD.p_sup
  · obtain ⟨μ, rfl⟩ := τ.σ.surjective μ
    obtain ⟨ν, rfl⟩ := τ.σ.surjective ν
    obtain ⟨x, hx, rfl⟩ := pre y hy.1
    rw [hK ν μ x hx, hK μ ν x hx]
    exact hD.K_skew μ ν x (fun h => hμν (congrArg τ.σ h)) ((hplaq μ ν (hFX hx)).1 hy)

end GridMaps
end CoreLean
