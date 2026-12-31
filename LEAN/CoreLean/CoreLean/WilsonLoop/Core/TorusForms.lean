module

public import CoreLean.WilsonLoop.Core.TorusCarried
public import CoreLean.WilsonLoop.Core.OldTermDomain
public import CoreLean.GridTransport

@[expose] public section

/-!
# The Forms of a Pair under a Grid Map between Two Tori

The forms `(A, K, ψ, p)` over a gauge field on a union `X` of cubes are transported by a grid map `τ` to forms on the second torus, which vanish off `τ(X)`. The numbers of the forms on `X` are
those of the transported forms on `τ(X)`, and so are the configuration and the second entry at the bonds of the sets. Hence the condition that the moved pairs lie in the domain of an old term is
carried to the second torus.

## Main Definitions

* `BaseForms.push`: the transported forms.

## Main Statements

* `BaseNums.push`: **the numbers of the transported forms**.
* `movedPair_map`: the moved pairs of corresponding pairs correspond.
* `MovesInto.push`: **the condition on the moved pairs is carried**.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedUnit RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex WalkFamilies WalkLocal GridMaps

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S S' : SeqDom} {n : ℕ} {X₀ : Set (Site (SequenceAverages.N0 S))}

/-! ### The transported forms -/

omit [NeZero N] in
/-- The transport of a function vanishes at a site, or it has the value at a site of the set. -/
theorem transport_cases (τ : GridMap S S' n X₀) (W : Set (Site (SequenceAverages.N0 S))) (y : Site (SequenceAverages.N0 S')) :
    (∀ f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, τ.transport W 0 f y = 0) ∨
      ∃ x, ∀ f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ, τ.transport W 0 f y = f x := by
  by_cases h : ∃ x, x ∈ W ∩ X₀ ∧ τ.map x = y
  · exact .inr ⟨h.choose, fun f => dite_eq_left h⟩
  · exact .inl fun f => dite_eq_right h

/-- **The forms `(A, K, ψ, p)` and the form of the base transported by a grid map**, zero off the image of `X`. -/
def BaseForms.push (τ : GridMap S S' n X₀) (X : Set (Tor (ellT S.L S.mT))) (P : BaseForms N S) : BaseForms N S' :=
  ⟨fun μ => τ.transport (fineSet S X) 0 (P.A (τ.σ.symm μ)), fun μ ν => τ.transport (fineSet S X) 0 (P.K (τ.σ.symm μ) (τ.σ.symm ν)), τ.transport (fineSet S X) 0 P.ψ,
    fun μ => τ.transport (fineSet S X) 0 (P.p (τ.σ.symm μ)), fun μ => τ.transport (fineSet S X) 0 (P.base (τ.σ.symm μ))⟩

section Push

variable (τ : GridMap S S' n X₀) {X : Set (Tor (ellT S.L S.mT))} {X' : Set (Tor (ellT S'.L S'.mT))} (hs : SameScales S S' n) (hW : fineSet S X ⊆ X₀) (hWW : τ.map '' fineSet S X = fineSet S' X')

omit [NeZero N] in
include hW in
/-- The values of the transported forms at the images. -/
theorem BaseForms.push_apply (P : BaseForms N S) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ fineSet S X) :
    (∀ μ, (P.push τ X).A (τ.σ μ) (τ.map x) = P.A μ x) ∧ (∀ μ ν, (P.push τ X).K (τ.σ μ) (τ.σ ν) (τ.map x) = P.K μ ν x) ∧ (P.push τ X).ψ (τ.map x) = P.ψ x ∧
      ∀ μ, (P.push τ X).p (τ.σ μ) (τ.map x) = P.p μ x := by
  refine ⟨fun μ => ?_, fun μ ν => ?_, τ.transport_map 0 _ hx (hW hx), fun μ => ?_⟩
  · exact (τ.transport_map 0 _ hx (hW hx)).trans (congrArg (fun κ => P.A κ x) (τ.σ.symm_apply_apply μ))
  · exact (τ.transport_map 0 _ hx (hW hx)).trans (congrArg₂ (fun κ ρ => P.K κ ρ x) (τ.σ.symm_apply_apply μ) (τ.σ.symm_apply_apply ν))
  · exact (τ.transport_map 0 _ hx (hW hx)).trans (congrArg (fun κ => P.p κ x) (τ.σ.symm_apply_apply μ))

include hs hW hWW in
/-- The plaquettes of the image. -/
theorem plaq_map_iff (μ ν : Fin 4) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ X₀) : PlaqIn (fineSet S' X') (τ.σ μ) (τ.σ ν) (τ.map x) ↔ PlaqIn (fineSet S X) μ ν x := by
  obtain ⟨h12, h12'⟩ := hs.twelve
  have h := plaqIn_ofs_mapW_iff τ (by omega) (by omega) hW hx μ (c := 0) (by norm_num) μ ν
  simp only [Pi.single_zero, ofs_zero] at h
  rw [← hWW]
  exact h

include hs hW hWW in
/-- **The numbers of the transported forms** are those of the forms. -/
theorem BaseNums.push {l : ℕ} (hX : IsCubeUnion S (gridSide S (S.L ^ S.mM) l) X) (hX' : IsCubeUnion S' (gridSide S' (S'.L ^ S'.mM) l) X') {U : Config N (SequenceAverages.N0 S)}
    {U' : Config N (SequenceAverages.N0 S')} (hU : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, U' (τ.σ μ) (τ.map x) = U μ x) {β t : ℝ} {P : BaseForms N S} (h : BaseNums G S X n β t U P)
    (h0 : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC) : BaseNums G S' X' n β t U' (P.push τ X) := by
  obtain ⟨h12, h12'⟩ := hs.twelve
  obtain ⟨hNj, hNj'⟩ := hs.large_of_le le_rfl
  have hsp : sp S'.L S'.k n = sp S.L S.k n := by rw [hs.L_eq, hs.k_eq]
  have hsp0 : 0 < sp S.L S.k n := Lattices.sp_pos (k := S.k) S.Lpos n
  have hmem : ∀ {f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (_ : ∀ x, f x ∈ G.lieC) y, τ.transport (fineSet S X) 0 f y ∈ G.lieC := fun {f} hf y => by
    obtain h1 | ⟨x, h1⟩ := transport_cases (N := N) τ (fineSet S X) y
    · rw [h1]; exact h0
    · rw [h1]; exact hf x
  have pre : ∀ y ∈ fineSet S' X', ∃ x ∈ fineSet S X, τ.map x = y := fun y hy => hWW.ge hy
  have hval := fun {x} (hx : x ∈ fineSet S X) => P.push_apply τ hW hx
  -- the Hölder numbers
  obtain ⟨C, hC, hCe⟩ := RetainedUnit.cubes_odd hX rfl
  obtain ⟨C', hC', hCe'⟩ := RetainedUnit.cubes_odd hX' (H := Blocks.half S.L (S.mM + l)) (by rw [hs.L_eq, hs.mM_eq])
  have eK : holderNormOn S'.L n U' β (fun q : Fin 4 × Fin 4 => (P.push τ X).K q.1 q.2)
      (fun q y y' => q.1 ≠ q.2 ∧ pairBox S' (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) y y' ⊆ X') =
      holderNormOn S.L n U β (fun q : Fin 4 × Fin 4 => P.K q.1 q.2) fun q x x' => q.1 ≠ q.2 ∧ pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ X := by
    have hval' := fun q : Fin 4 × Fin 4 => fun x (hx : x ∈ fineSet S X) => (hval hx).2.1 q.1 q.2
    generalize hKK : (P.push τ X).K = K' at hval' ⊢
    clear hKK hval pre
    subst hCe hCe'
    exact holderOn_map τ (by omega) (by omega) hs.L_eq hC hC' hW hWW (fun q : Fin 4 × Fin 4 => squareOffsets q.1 q.2) (fun q => squareOffsets_nonempty q.1 q.2)
      (fun q => by simp [squareOffsets]) (fun q => squareOffsets_range q.1 q.2) (fun q => q.1 ≠ q.2) (Equiv.prodCongr τ.σ τ.σ) (fun q => τ.σ.injective.ne_iff)
      (fun q ν => offsets_perm τ.σ (squareOffsets_perm τ.σ q.1 q.2) _ _ ν) n hNj hNj' (fun μ y h1 h2 => hU μ y ⟨h1, h2⟩) β _ _ hval'
  have eψ : holderNormOn S'.L n U' β (fun _ : Unit => (P.push τ X).ψ) (fun _ y y' => True ∧ pairBox S' siteOffsets siteOffsets_nonempty y y' ⊆ X') =
      holderNormOn S.L n U β (fun _ : Unit => P.ψ) fun _ x x' => True ∧ pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X := by
    have hval' := fun (_ : Unit) => fun x (hx : x ∈ fineSet S X) => (hval hx).2.2.1
    generalize hKK : (P.push τ X).ψ = ψ' at hval' ⊢
    clear hKK hval pre eK
    subst hCe hCe'
    exact holderOn_map τ (by omega) (by omega) hs.L_eq hC hC' hW hWW (fun _ : Unit => siteOffsets) (fun _ => siteOffsets_nonempty) (fun _ => by simp [siteOffsets])
      (fun _ o ho κ => by simp [siteOffsets] at ho; subst ho; simp) (fun _ => True) (Equiv.refl Unit) (fun _ => Iff.rfl) (fun _ ν => by simp [siteOffsets]) n hNj hNj'
      (fun μ y h1 h2 => hU μ y ⟨h1, h2⟩) β _ _ hval'
  have hsq : 0 < sp S.L S.k n ^ 2 := pow_pos hsp0 2
  have hq : 0 ≤ t / sp S.L S.k n ^ 2 := div_nonneg h.nonneg hsq.le
  have bK := (holderNormOn_le_iff (L := S'.L) (j := n) (U := U') (β := β) (f := fun q : Fin 4 × Fin 4 => (P.push τ X).K q.1 q.2)
    (P := fun q y y' => q.1 ≠ q.2 ∧ pairBox S' (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) y y' ⊆ X') hq).1
    (eK.trans_le ((holderNormOn_le_iff hq).2 fun q x x' γ hP hxx hd hγ => (le_div_iff₀' hsq).2 (h.K_holder q.1 q.2 x x' γ hP.1 hP.2 hxx hd hγ)))
  have bψ := (holderNormOn_le_iff (L := S'.L) (j := n) (U := U') (β := β) (f := fun _ : Unit => (P.push τ X).ψ)
    (P := fun _ y y' => True ∧ pairBox S' siteOffsets siteOffsets_nonempty y y' ⊆ X') hq).1
    (eψ.trans_le ((holderNormOn_le_iff hq).2 fun q x x' γ hP hxx hd hγ => (le_div_iff₀' hsq).2 (h.ψ_holder x x' γ hP.2 hxx hd hγ)))
  refine ⟨fun μ => hmem (h.A_mem _), fun μ ν => hmem (h.K_mem _ _), hmem h.ψ_mem, fun μ => hmem (h.p_mem _), fun μ ν y => ?_, h.nonneg, fun μ' y hy => ?_, fun μ' ν' y hy => ?_,
    fun μ' ν' y hne hy => ?_, fun μ ν y y' γ hne hb hyy hd hγ => ?_, fun y hy => ?_, fun y y' γ hb hyy hd hγ => ?_, fun μ' y hy => ?_⟩
  · obtain h1 | ⟨x, h1⟩ := transport_cases (N := N) τ (fineSet S X) y
    · exact (h1 _).trans (((congrArg Neg.neg (h1 _)).trans neg_zero).symm)
    · exact (h1 _).trans ((h.skew _ _ x).trans (congrArg Neg.neg (h1 _)).symm)
  · obtain ⟨μ, rfl⟩ := τ.σ.surjective μ'
    obtain ⟨x, hx, rfl⟩ := pre y hy.1
    rw [(hval hx).1 μ, hsp]
    exact h.A_sup μ x ((bond_map_iff τ hs hW hWW (hW hx)).1 hy)
  · obtain ⟨μ, rfl⟩ := τ.σ.surjective μ'
    obtain ⟨ν, rfl⟩ := τ.σ.surjective ν'
    obtain ⟨x, hx, rfl⟩ := pre y hy.1
    have hp := (plaq_map_iff τ hs hW hWW μ ν (hW hx)).1 hy
    have e : Transports.gradU (aC S') U' (P.push τ X).A (τ.σ μ, τ.σ ν) (τ.map x) = Transports.gradU (aC S) U P.A (μ, ν) x := by
      show (aC S')⁻¹ • (Ad (U' (τ.σ μ) (τ.map x)) ((P.push τ X).A (τ.σ ν) (τ.map x + CoreLean.unit _ (τ.σ μ))) - (P.push τ X).A (τ.σ ν) (τ.map x)) =
        (aC S)⁻¹ • (Ad (U μ x) (P.A ν (x + CoreLean.unit _ μ)) - P.A ν x)
      rw [← τ.map_add_unit (by omega) (by omega) μ (hW hx) (hW hp.2.1), (hval hx).1 ν, (hval hp.2.1).1 ν, hU μ x ⟨hx, hp.2.1⟩, hs.aC_eq]
    rw [e, hsp]
    exact h.A_grad μ ν x hp
  · obtain ⟨μ, rfl⟩ := τ.σ.surjective μ'
    obtain ⟨ν, rfl⟩ := τ.σ.surjective ν'
    obtain ⟨x, hx, rfl⟩ := pre y hy.1
    rw [(hval hx).2.1 μ ν, hsp]
    exact h.K_sup μ ν x (fun e => hne (congrArg τ.σ e)) ((plaq_map_iff τ hs hW hWW μ ν (hW hx)).1 hy)
  · rw [hsp]
    exact (le_div_iff₀' hsq).1 (bK (μ, ν) y y' γ ⟨hne, hb⟩ hyy hd hγ)
  · obtain ⟨x, hx, rfl⟩ := pre y hy
    rw [(hval hx).2.2.1, hsp]
    exact h.ψ_sup x hx
  · rw [hsp]
    exact (le_div_iff₀' hsq).1 (bψ () y y' γ ⟨trivial, hb⟩ hyy hd hγ)
  · obtain ⟨μ, rfl⟩ := τ.σ.surjective μ'
    obtain ⟨x, hx, rfl⟩ := pre y hy.1.1
    rw [(hval hx).2.2.2 μ, hsp]
    exact h.p_sup μ x ((interior_map_iff τ hs hW hWW (hW hx)).1 hy)

omit [NeZero N] in
/-- Real forms are transported to real forms. -/
theorem BaseForms.IsReal.push {P : BaseForms N S} (h : P.IsReal G) (h0 : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) : (P.push τ X).IsReal G := by
  have hmem : ∀ {f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (_ : ∀ x, f x ∈ G.lie) y, τ.transport (fineSet S X) 0 f y ∈ G.lie := fun {f} hf y => by
    obtain h1 | ⟨x, h1⟩ := transport_cases (N := N) τ (fineSet S X) y
    · rw [h1]; exact h0
    · rw [h1]; exact hf x
  exact ⟨fun μ => hmem (h.A _), fun μ ν => hmem (h.K _ _), hmem h.ψ, fun μ => hmem (h.p _)⟩

include hs hW hWW in
/-- **The pair of the transported forms** at the bonds and at the interior bonds of the image. -/
theorem BaseForms.push_pair {U : Config N (SequenceAverages.N0 S)} {U' : Config N (SequenceAverages.N0 S')} (hU : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, U' (τ.σ μ) (τ.map x) = U μ x)
    (P : BaseForms N S) : (∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, (P.push τ X).cfg U' (τ.σ μ) (τ.map x) = P.cfg U μ x) ∧
      ∀ μ x, IsInteriorBond S (fineSet S X) μ x → (P.push τ X).second U' (τ.σ μ) (τ.map x) = P.second U μ x := by
  obtain ⟨h12, h12'⟩ := hs.twelve
  have hval := fun {x} (hx : x ∈ fineSet S X) => P.push_apply τ hW hx
  refine ⟨fun μ x hx => ?_, fun μ x hx => ?_⟩
  · show expU ((Complex.I * aC S') • (P.push τ X).A (τ.σ μ) (τ.map x)) * U' (τ.σ μ) (τ.map x) = expU ((Complex.I * aC S) • P.A μ x) * U μ x
    rw [(hval hx.1).1 μ, hU μ x hx, hs.aC_eq]
  · show Ds2 (aC S') U' (P.push τ X).K (τ.σ μ) (τ.map x) + D0 (aC S') U' (P.push τ X).ψ (τ.σ μ) (τ.map x) + (P.push τ X).p (τ.σ μ) (τ.map x) =
      Ds2 (aC S) U P.K μ x + D0 (aC S) U P.ψ μ x + P.p μ x
    rw [hs.aC_eq, Ds2_map τ (by omega) (by omega) hW (aC S) hU (fun μ ν y hy => (hval hy).2.1 μ ν) hx,
      D0_map τ (by omega) (by omega) hW (aC S) hU (fun y hy => (hval hy).2.2.1) hx.1, (hval hx.1.1).2.2.2 μ]

include hs hW hWW in
/-- **The moved pairs of corresponding pairs correspond**, for the pullback of the field of the move. -/
theorem movedPair_map (hG : G.LieInput) {Q : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} {Q' : Config N (SequenceAverages.N0 S') × Form1 N (SequenceAverages.N0 S')}
    (h1 : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, Q'.1 (τ.σ μ) (τ.map x) = Q.1 μ x) (h2 : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → Q'.2 (τ.σ μ) (τ.map x) = Q.2 μ x)
    (H' : Form1 N (SequenceAverages.N0 S')) :
    (∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, (pairMove hG Q' H').1 (τ.σ μ) (τ.map x) = (pairMove hG Q (pullForm τ X H')).1 μ x) ∧
      ∀ μ x, IsInteriorBond S (fineSet S X) μ x → (pairMove hG Q' H').2 (τ.σ μ) (τ.map x) = (pairMove hG Q (pullForm τ X H')).2 μ x := by
  have hE : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, expMul (aC S') H' Q'.1 (τ.σ μ) (τ.map x) = expMul (aC S) (pullForm τ X H') Q.1 μ x := fun μ x hx => by
    show expU ((Complex.I * aC S') • H' (τ.σ μ) (τ.map x)) * Q'.1 (τ.σ μ) (τ.map x) = expU ((Complex.I * aC S) • pullForm τ X H' μ x) * Q.1 μ x
    rw [h1 μ x hx, hs.aC_eq, show pullForm τ X H' μ x = H' (τ.σ μ) (τ.map x) from ite_eq_left hx]
  refine ⟨hE, fun μ x hx => ?_⟩
  show movedSecond S' hG Q'.1 Q'.2 H' 0 (τ.σ μ) (τ.map x) = movedSecond S hG Q.1 Q.2 (pullForm τ X H') 0 μ x
  rw [movedSecond_zero, movedSecond_zero, h2 μ x hx, current_map τ hG hs hW hWW hE hx, current_map τ hG hs hW hWW h1 hx]

include hs hW hWW in
/-- **The condition that the moved pairs lie in the domain of an old term is carried** by a grid map which carries the domain. -/
theorem MovesInto.push (hG : G.LieInput) {l : ℕ} (hX : IsCubeUnion S (gridSide S (S.L ^ S.mM) l) X) (hX' : IsCubeUnion S' (gridSide S' (S'.L ^ S'.mM) l) X') {V : Config N (SequenceAverages.N0 S)}
    {V' : Config N (SequenceAverages.N0 S')} (hV : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, V' (τ.σ μ) (τ.map x) = V μ x)
    {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))} {𝔇' : Set (Config N (SequenceAverages.N0 S') × Form1 N (SequenceAverages.N0 S'))}
    (h𝔇 : ∀ Q ∈ 𝔇, ∀ Q' : Config N (SequenceAverages.N0 S') × Form1 N (SequenceAverages.N0 S'), (∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, Q'.1 (τ.σ μ) (τ.map x) = Q.1 μ x) →
      (∀ μ x, IsInteriorBond S (fineSet S X) μ x → Q'.2 (τ.σ μ) (τ.map x) = Q.2 μ x) → Q' ∈ 𝔇')
    {β t tb : ℝ} {Qj : Prop} {P : BaseForms N S} (h : MovesInto hG X n β t Qj tb V 𝔇 P) : MovesInto hG X' n β t Qj tb V' 𝔇' (P.push τ X) := by
  obtain ⟨t₁, ε, Pf, ht, hB, hD⟩ := h
  have h0 : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  have hzero : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie := G.zero_mem_lie
  have han : ∀ {f : ℂ → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {z : ℂ} (_ : ∀ x, AnalyticAt ℂ (fun z => f z x) z) y,
      AnalyticAt ℂ (fun z => τ.transport (fineSet S X) 0 (f z) y) z := fun {f z} hf y => by
    obtain h1 | ⟨x, h1⟩ := transport_cases (N := N) τ (fineSet S X) y
    · simp only [h1]; exact analyticAt_const
    · simp only [h1]; exact hf x
  refine ⟨t₁, ε, fun z => (Pf z).push τ X, ht, ⟨hB.pos, fun z hz μ => han (hB.anA z hz _), fun z hz μ ν => han (hB.anK z hz _ _), fun z hz => han (hB.anψ z hz), fun z hz μ => han (hB.anp z hz _),
    congrArg (fun P : BaseForms N S => P.push τ X) hB.at_I, fun r hr => (hB.real r hr).push τ hzero, fun z hz => (hB.nums z hz).push τ hs hW hWW hX hX' hV h0⟩, fun z hz H hH hb => ?_⟩
  obtain ⟨e1, e2⟩ := (Pf z).push_pair τ hs hW hWW hV
  obtain ⟨e3, e4⟩ := movedPair_map τ hs hW hWW hG (Q := ((Pf z).cfg V, (Pf z).second V)) (Q' := (((Pf z).push τ X).cfg V', ((Pf z).push τ X).second V')) e1 e2 H
  refine h𝔇 _ (hD z hz (pullForm τ X H) (fun ν x => ?_) (fieldBounds_pull τ hs hW hWW le_rfl hX hX' hV hb)) _ e3 e4
  unfold pullForm
  split_ifs
  · exact hH _ _
  · exact h0

end Push

end CoreLean.WilsonLoop

end
