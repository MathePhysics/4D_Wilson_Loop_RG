module

public import CoreLean.LASpaceTransport
public import CoreLean.GridDG9
public import CoreLean.GridDG12
public import CoreLean.GridDG16
public import CoreLean.GridQData
public import CoreLean.GridVecGreen

@[expose] public section

/-! # Grid maps which keep the directions

The gauge of a cube (`cubeU`) is formed from the holonomies along the segments of a tree in a fixed order of the
directions. So the gauge, and what is built from it (the chart of a cube, its data, and its critical point), is carried
by a grid map only when the grid map keeps the directions, `σ = 1`. The class `WGrid.DirFixed` states this condition;
the files on the cube charts assume it. For such grid maps this file gives the forms of the statements on the offsets,
the units, the transports, and the averages in which no permutation occurs.
* `WGrid.DirFixed`, `WGrid.σ_fix`, `WGrid.map_ofs₁`, `WGrid.map_add_unit₁`, `WGrid.ofs_mem_image_iff₁`,
  `WGrid.agreeP₁`, `WGrid.agreeOn₁`, `WGrid.agreeOn_of_box`, `WGrid.transportF1L₁`, `WGrid.bondsOf_map₁`,
  `WGrid.bondsOf_pre₁`, `trans_agree₂`, `Mcfg_agree₂`, `Qcomp_agree₂`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal SequenceOperators SequenceIndex SequenceAverages
  BlockFormDirichlet.LayerBump LatticePaths MultiscaleAverages BlockPaths

variable {N : ℕ}

/-- **The mean transports of configurations agreeing on a box agree**, for two numbers `h` equal as numbers. -/
lemma trans_agree₂ (hh hh' : ℕ) (hhh : hh' = hh) {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n}
    {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ} (hA : AgreeOn V V' y y' R) (hR : 4 * hh + 1 ≤ R)
    (x' : Pts hh') :
    RelativeAverage.trans V' y' hh' x' = RelativeAverage.trans V y hh (cast (congrArg Pts hhh) x') := by
  subst hhh
  exact trans_agree hA hh' hR x'

/-- **The relative averages of configurations agreeing on a box agree**, for two numbers `h` equal as numbers. -/
lemma Mcfg_agree₂ (hh hh' : ℕ) (hhh : hh' = hh) {m k m' k' : ℕ} (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) {j : ℕ} (hj : j < k) (hj' : j < k')
    {V : Config N (nn hh m k j)} {V' : Config N (nn hh' m' k' j)} {y : Site (nn hh m k (j + 1))}
    {y' : Site (nn hh' m' k' (j + 1))} {R R' : ℕ} (hA : AgreeOn V V' (up hh m k j y) (up hh' m' k' j y') R)
    (hR : (2 * hh + 1) * R' + 5 * hh + (2 * hh + 1) + 1 ≤ R) :
    AgreeOn (Mcfg hh m k inN log j V) (Mcfg hh' m' k' inN log j V') y y' R' := by
  subst hh'
  exact Mcfg_agree hh inN log hj hj' hA hR

/-- **The linear averages of forms agreeing on a box agree**, for two numbers `h` equal as numbers. -/
lemma Qcomp_agree₂ (hh hh' : ℕ) (hhh : hh' = hh) {m k m' k' : ℕ} (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)
    (U : Config N (nn hh m k 0)) (U' : Config N (nn hh' m' k' 0)) (A : Form1 N (nn hh m k 0))
    (A' : Form1 N (nn hh' m' k' 0)) (K₀ : ℕ) (hsm : ∀ j < K₀, 2 * ((7 * hh + 2 : ℕ) : ℤ) < (nn hh m k j : ℤ))
    (hsm' : ∀ j < K₀, 2 * ((7 * hh + 2 : ℕ) : ℤ) < (nn hh' m' k' j : ℤ)) (l : ℕ) (hl : l ≤ k) (hl' : l ≤ k')
    (hlK : l ≤ K₀) (y : Site (nn hh m k l)) (y' : Site (nn hh' m' k' l)) (R : ℕ)
    (hU : AgreeOn U U' (upN hh m k l y) (upN hh' m' k' l y') (radL hh l R))
    (hA : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL hh l R : ℤ)) → ∀ μ,
      A' μ (ofs (upN hh' m' k' l y') v) = A μ (ofs (upN hh m k l y) v))
    (v : Fin 4 → ℤ) (hv : ∀ i, |v i| ≤ (R : ℤ)) (κ : Fin 4) :
    Qcomp hh' m' k' inN log U' l A' κ (ofs y' v) = Qcomp hh m k inN log U l A κ (ofs y v) := by
  subst hh'
  exact Qcomp_agree hh inN log U U' A A' K₀ hsm hsm' l hl hl' hlK y y' R hU hA v hv κ

namespace WGrid

/-- **The grid map keeps the directions.** -/
class DirFixed (G : WGrid) : Prop where
  σ_eq : G.τ.σ = 1

variable (G : WGrid) [hG1 : G.DirFixed]

lemma σ_fix (μ : Fin 4) : G.τ.σ μ = μ := by rw [hG1.σ_eq]; rfl

lemma comp_σ_symm (w : Fin 4 → ℤ) : w ∘ G.τ.σ.symm = w := by rw [hG1.σ_eq]; rfl

lemma map_ofs₁ {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) {w : Fin 4 → ℤ} (hxw : ofs x w ∈ G.X)
    (hw : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ)) (hw' : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ)) :
    G.τ.map (ofs x w) = ofs (G.τ.map x) w :=
  (G.τ.map_ofs hx hxw hw hw').trans (congrArg (ofs _) (G.comp_σ_symm w))

lemma map_add_unit₁ {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) {μ : Fin 4}
    (hx' : x + unit (SequenceAverages.N0 G.T) μ ∈ G.X) :
    G.τ.map (x + unit (SequenceAverages.N0 G.T) μ) = G.τ.map x + unit (SequenceAverages.N0 G.T') μ :=
  (G.map_add_unitZ hx hx').trans (congrArg (fun κ => G.τ.map x + unit (SequenceAverages.N0 G.T') κ) (G.σ_fix μ))

lemma ofs_mem_image_iff₁ {A : Set (Site (SequenceAverages.N0 G.T))} (hA : A ⊆ G.X)
    {x₀ : Site (SequenceAverages.N0 G.T)} (hx₀ : x₀ ∈ G.X) {w : Fin 4 → ℤ}
    (hw : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ)) (hw' : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ)) :
    ofs (G.τ.map x₀) w ∈ G.τ.map '' A ↔ ofs x₀ w ∈ A := by
  have h := G.τ.ofs_mem_image_iff hA hx₀ hw hw'
  rwa [G.comp_σ_symm] at h

lemma agreeP₁ {n n' : ℕ} {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (h : AgreeOn V V' y y' R) : AgreeP G.τ.σ V V' y y' R := by
  rw [hG1.σ_eq]; exact h.toP

lemma agreeOn₁ {n n' : ℕ} {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (h : AgreeP G.τ.σ V V' y y' R) : AgreeOn V V' y y' R := by
  rw [hG1.σ_eq] at h; exact h

/-- **Configurations agreeing at the sites of a box and their images agree on the box.** -/
lemma agreeOn_of_box {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {y : Site (SequenceAverages.N0 G.T)} (hy : y ∈ G.X) {R : ℕ}
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) →
      ofs y w ∈ G.X ∧ ∀ μ, U' μ (G.τ.map (ofs y w)) = U μ (ofs y w))
    (hR : 2 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hR' : 2 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ)) :
    AgreeOn U U' y (G.τ.map y) R := by
  intro w hw μ
  obtain ⟨hX, hU⟩ := hbox w hw
  rw [← G.map_ofs₁ hy hX (fun i => by have := hw i; omega) (fun i => by have := hw i; omega)]
  exact hU μ

lemma transportF1L₁ (Y : Set (Site (SequenceAverages.N0 G.T))) (A : Form1 N (SequenceAverages.N0 G.T)) (μ : Fin 4) :
    G.τ.transportF1L Y A μ = G.τ.transportL Y (A μ) :=
  (congrArg (G.τ.transportF1L Y A) (G.σ_fix μ)).symm.trans (GridMap.transportF1L_apply G.τ Y A μ)

lemma bondsOf_map₁ {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ bondsOf W μ) : G.τ.map x ∈ bondsOf (G.τ.map '' W) μ := by
  have h := G.bondsOf_map hW hx
  rwa [G.σ_fix] at h

lemma bondsOf_pre₁ {W : Set (Site (SequenceAverages.N0 G.T))} (hW : W ⊆ G.X) {μ : Fin 4}
    {y : Site (SequenceAverages.N0 G.T')} (hy : y ∈ bondsOf (G.τ.map '' W) μ) : ∃ x ∈ bondsOf W μ, G.τ.map x = y :=
  G.bondsOf_pre hW (by rw [G.σ_fix]; exact hy)

end WGrid

end GridMaps
end CoreLean

end

end
