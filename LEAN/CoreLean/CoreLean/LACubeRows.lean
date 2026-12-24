module

public import CoreLean.LAChartTransport
public import CoreLean.GridDG23
public import CoreLean.LACubeNorm

@[expose] public section

/-! # The relative averages at corresponding bonds of the layers of minimal sequences

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the hypothesis `Q A' = 𝔟'` of the uniqueness
clause of `thm:critical`(ii) for the transported comparison solution. The constraint rows `Q(A)(c) = 𝖷(A)(c)` of a form
at a bond `c` of the layers are formed from the nonlinear relative average `B^{(j)}(c)` (`remMap`) and from its
linearisation (`Qseq`, through `Qcomp`) at the triple of the bond; these read the sequence only through `h`, `m_𝕋`, `k`
and the triple. At corresponding bonds `c` and `c' = τ(c)` of the minimal sequences of corresponding sets
(`minLbMap`), at the trivial base, and for forms agreeing on the fine boxes of the radius `radL_j 0` about the initial
sites, the nonlinear relative averages agree (`remMap_minimal`, from `Bseq_agree₂`, as `remMap_near` on the walk
tori).
* `remMap_minimal`, `Qseq_minimal`, `constraint_minimal`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SequenceAverages
  RetainedSmallField SequenceIndex BlockFormDirichlet.LayerBump RelativeAverage

variable {N : ℕ}

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))

local notation "M" => minimalSeq G.T m₁ mc Z m hm hmc
local notation "M'" => minimalSeq G.T' m₁ mc Z' m hm' hmc'

/-- **The nonlinear relative averages at corresponding bonds of the layers of minimal sequences agree** (see the
module documentation). -/
theorem remMap_minimal [NeZero N]
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (c : LBond (M)) (hc : initialFine (M) c ∈ G.X)
    (hend : ofs (initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈ G.X)
    (A : Form1 N (SequenceAverages.N0 G.T)) (A' : Form1 N (SequenceAverages.N0 G.T'))
    (hA : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) → ∀ μ,
      A' (G.τ.σ μ) (ofs (G.τ.map (initialFine (M) c)) (v ∘ G.τ.σ.symm)) = A μ (ofs (initialFine (M) c) v))
    (hrem : G.τ.σ = 1 ∨ RemBox (SequenceAverages.hS (M)) (M).mT (M).k (oneC : Config N (SequenceAverages.N0 G.T))
      (PairConcrete.aC (M) • A) c.1.1 (SequenceAverages.crd (M) c.1.1 ((M).ef (initialFine (M) c))) 0) :
    PairConcrete.remMap (M') (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (oneC : Config N (SequenceAverages.N0 G.T')) (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend)
        A' =
      PairConcrete.remMap (M) (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (oneC : Config N (SequenceAverages.N0 G.T)) c A := by
  have hkT : c.1.1 ≤ (M).k := c.property.1
  have hkT' : c.1.1 ≤ (M').k := by
    have h : c.1.1 ≤ G.T.k := hkT
    show c.1.1 ≤ G.T'.k
    rw [show G.T'.k = G.T.k from G.hk]; exact h
  have hlat : Blocks.InLat (M).L c.1.1 (initialFine (M) c) := initialFine_inLat (M) c
  have hlat' : Blocks.InLat (M').L c.1.1 (G.τ.map (initialFine (M) c)) := by
    rw [← G.initialFine_minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend]
    exact initialFine_inLat (M') _
  have e1 : upN (SequenceAverages.hS (M)) G.T.mT G.T.k c.1.1
      (SequenceAverages.crd (M) c.1.1 ((M).ef (initialFine (M) c))) = initialFine (M) c :=
    upN_crd (M) c.1.1 hkT _ hlat
  have e2 : upN (SequenceAverages.hS (M')) G.T'.mT G.T'.k c.1.1
      (SequenceAverages.crd (M') c.1.1 ((M').ef (G.τ.map (initialFine (M) c)))) = G.τ.map (initialFine (M) c) :=
    upN_crd (M') c.1.1 hkT' _ hlat'
  refine (remMap_bond (M') _ _ _ _ _).trans (Eq.trans ?_ (remMap_bond (M) _ _ _ _ _).symm)
  rw [G.initialFine_minLbMap]
  show PairConcrete.Bseq (SequenceAverages.hS (M')) (M').mT (M').k _ _ (oneC : Config N (SequenceAverages.N0 G.T'))
      (PairConcrete.aC (M') • A') c.1.1 (G.τ.σ c.1.2.2)
      (SequenceAverages.crd (M') c.1.1 ((M').ef (G.τ.map (initialFine (M) c)))) = _
  have key := Bseq_agreeP₂ (σ := G.τ.σ) (SequenceAverages.hS (M)) (SequenceAverages.hS (M')) G.hS_eq (oneC : Config N (SequenceAverages.N0 G.T))
    (oneC : Config N (SequenceAverages.N0 G.T')) (PairConcrete.aC (M) • A) (PairConcrete.aC (M') • A') c.1.1
    hkT hkT' (SequenceAverages.crd (M) c.1.1 ((M).ef (initialFine (M) c)))
    (SequenceAverages.crd (M') c.1.1 ((M').ef (G.τ.map (initialFine (M) c)))) 0 (fun _ _ _ => rfl) (fun v hv μ => by
      rw [e1, e2]
      have hac : PairConcrete.aC (M') = PairConcrete.aC (M) := G.aC_eq
      rw [hac]
      show PairConcrete.aC (M) • A' (G.τ.σ μ) (ofs (G.τ.map (initialFine (M) c)) (v ∘ G.τ.σ.symm)) =
        PairConcrete.aC (M) • A μ (ofs (initialFine (M) c) v)
      rw [hA v hv μ]) hrem 0 (fun i => by simp) c.1.2.2
  have h1 : SequenceAverages.crd (M') c.1.1 ((M').ef (G.τ.map (initialFine (M) c))) =
      LatticePaths.ofs (SequenceAverages.crd (M') c.1.1 ((M').ef (G.τ.map (initialFine (M) c)))) 0 :=
    (funext (ofs_zero_apply _)).symm
  have h2 : SequenceAverages.crd (M) c.1.1 ((M).ef (initialFine (M) c)) =
      LatticePaths.ofs (SequenceAverages.crd (M) c.1.1 ((M).ef (initialFine (M) c))) 0 :=
    (funext (ofs_zero_apply _)).symm
  rw [h1, h2]
  exact key

/-- **The linearised relative averages at corresponding bonds of the layers of minimal sequences agree**: `Qcomp_agree₂`
at the trivial base, the coarse lattices of the levels below the scale of the bond being large (`hNbig`, `hNbig'`). -/
theorem Qseq_minimal [NeZero N]
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (c : LBond (M)) (hc : initialFine (M) c ∈ G.X)
    (hend : ofs (initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈ G.X)
    (hNbig : ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M)) (M).mT (M).k j : ℤ))
    (hNbig' : ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M')) (M').mT (M').k j : ℤ))
    (A : Form1 N (SequenceAverages.N0 G.T)) (A' : Form1 N (SequenceAverages.N0 G.T'))
    (hA : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) → ∀ μ,
      A' (G.τ.σ μ) (ofs (G.τ.map (initialFine (M) c)) (v ∘ G.τ.σ.symm)) = A μ (ofs (initialFine (M) c) v)) :
    SequenceAverages.Qseq (M') (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (oneC : Config N (SequenceAverages.N0 G.T')) A'
        (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) =
      SequenceAverages.Qseq (M) (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (oneC : Config N (SequenceAverages.N0 G.T)) A c := by
  have hkT : c.1.1 ≤ (M).k := c.property.1
  have hkT' : c.1.1 ≤ (M').k := by
    have h : c.1.1 ≤ G.T.k := hkT
    show c.1.1 ≤ G.T'.k
    rw [show G.T'.k = G.T.k from G.hk]; exact h
  have hlat : Blocks.InLat (M).L c.1.1 (initialFine (M) c) := initialFine_inLat (M) c
  have hlat' : Blocks.InLat (M').L c.1.1 (G.τ.map (initialFine (M) c)) := by
    rw [← G.initialFine_minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend]
    exact initialFine_inLat (M') _
  have e1 : upN (SequenceAverages.hS (M)) G.T.mT G.T.k c.1.1
      (SequenceAverages.crd (M) c.1.1 ((M).ef (initialFine (M) c))) = initialFine (M) c :=
    upN_crd (M) c.1.1 hkT _ hlat
  have e2 : upN (SequenceAverages.hS (M')) G.T'.mT G.T'.k c.1.1
      (SequenceAverages.crd (M') c.1.1 ((M').ef (G.τ.map (initialFine (M) c)))) = G.τ.map (initialFine (M) c) :=
    upN_crd (M') c.1.1 hkT' _ hlat'
  have hc1 : c.1.2.1 = (M).ef (initialFine (M) c) := (ef_initialFine (M) c).symm
  show MultiscaleAverages.Qcomp (SequenceAverages.hS (M')) G.T'.mT G.T'.k _ _ (oneC : Config N (SequenceAverages.N0 G.T')) c.1.1 A'
      (G.τ.σ c.1.2.2) (SequenceAverages.crd (M') c.1.1 ((M').ef (G.τ.map (initialFine (M) c)))) =
    MultiscaleAverages.Qcomp (SequenceAverages.hS (M)) G.T.mT G.T.k _ _ (oneC : Config N (SequenceAverages.N0 G.T)) c.1.1 A
      c.1.2.2 (SequenceAverages.crd (M) c.1.1 c.1.2.1)
  rw [hc1]
  have key := Qcomp_agreeP₂ (σ := G.τ.σ) (SequenceAverages.hS (M)) (SequenceAverages.hS (M')) G.hS_eq (oneC : Config N (SequenceAverages.N0 G.T))
    (oneC : Config N (SequenceAverages.N0 G.T')) A A' c.1.1 hNbig hNbig' c.1.1 hkT hkT' le_rfl
    (SequenceAverages.crd (M) c.1.1 ((M).ef (initialFine (M) c)))
    (SequenceAverages.crd (M') c.1.1 ((M').ef (G.τ.map (initialFine (M) c)))) 0 (fun _ _ _ => rfl)
    (fun v hv μ => by rw [e1, e2]; exact hA v hv μ) (Or.inr fun v _ => sgood_one (N := N) (M) _ _) 0 (fun i => by simp) c.1.2.2
  have h1 : SequenceAverages.crd (M') c.1.1 ((M').ef (G.τ.map (initialFine (M) c))) =
      LatticePaths.ofs (SequenceAverages.crd (M') c.1.1 ((M').ef (G.τ.map (initialFine (M) c)))) 0 :=
    (funext (ofs_zero_apply _)).symm
  have h2 : SequenceAverages.crd (M) c.1.1 ((M).ef (initialFine (M) c)) =
      LatticePaths.ofs (SequenceAverages.crd (M) c.1.1 ((M).ef (initialFine (M) c))) 0 :=
    (funext (ofs_zero_apply _)).symm
  rw [h1, h2]
  exact key

/-- **The constraint rows at corresponding bonds of the layers of the reblocked minimal sequences agree**: the row
`𝖷(A)(c) = Qseq A c + a_c⁻¹ Cseq(A)(c)`, `Cseq = remMap - a_c Qseq`, at the trivial base (`Qseq_minimal`,
`remMap_minimal`; the spacings `a_c` of corresponding bonds agree). -/
theorem constraint_minimal [NeZero N] (hm₁ : m₁ ≤ mc)
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
    (c : LBond (M)) (hc : initialFine (M) c ∈ G.X)
    (hend : ofs (initialFine (M) c) (Pi.single c.1.2.2 ((G.S.L ^ c.1.1 : ℕ) : ℤ)) ∈ G.X)
    (hNbig : ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M)) (M).mT (M).k j : ℤ))
    (hNbig' : ∀ j < c.1.1, 2 * ((7 * SequenceAverages.hS (M) + 2 : ℕ) : ℤ) <
      (MultiscaleAverages.nn (SequenceAverages.hS (M')) (M').mT (M').k j : ℤ))
    (ΩD : Set (Tor (ellT G.T.L G.T.mT))) (ΩD' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (hcR : c ∈ BlockFormDirichlet.retainedLayerBonds
      (retainedBaseReblock (M) m₁ hm₁ (retained_base_cells hm₁)) ΩD)
    (hcR' : G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend ∈ BlockFormDirichlet.retainedLayerBonds
      (retainedBaseReblock (M') m₁ hm₁ (retained_base_cells hm₁)) ΩD')
    (A : Form1 N (SequenceAverages.N0 G.T)) (A' : Form1 N (SequenceAverages.N0 G.T'))
    (hA : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL (SequenceAverages.hS G.T) c.1.1 0 : ℤ)) → ∀ μ,
      A' (G.τ.σ μ) (ofs (G.τ.map (initialFine (M) c)) (v ∘ G.τ.σ.symm)) = A μ (ofs (initialFine (M) c) v))
    (hrem : G.τ.σ = 1 ∨ RemBox (SequenceAverages.hS (M)) (M).mT (M).k (oneC : Config N (SequenceAverages.N0 G.T))
      (PairConcrete.aC (M) • A) c.1.1 (SequenceAverages.crd (M) c.1.1 ((M).ef (initialFine (M) c))) 0) :
    WalkLocal.retainedLinearisingConstraint (S := retainedBaseReblock (M') m₁ hm₁ (retained_base_cells hm₁)) ΩD'
        (oneC : Config N (SequenceAverages.N0 G.T')) A'
        ⟨G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend, hcR'⟩ =
      WalkLocal.retainedLinearisingConstraint (S := retainedBaseReblock (M) m₁ hm₁ (retained_base_cells hm₁)) ΩD
        (oneC : Config N (SequenceAverages.N0 G.T)) A ⟨c, hcR⟩ := by
  have hQ := G.Qseq_minimal hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend hNbig hNbig' A A' hA
  have hR := G.remMap_minimal hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend A A' hA hrem
  have hac : (((G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend).ac : ℝ) : ℂ) = ((c.ac : ℝ) : ℂ) := by
    show ((sp G.T'.L G.T'.k c.1.1 : ℝ) : ℂ) = ((sp G.T.L G.T.k c.1.1 : ℝ) : ℂ)
    rw [show G.T'.L = G.T.L from G.hL, show G.T'.k = G.T.k from G.hk]
  show SequenceAverages.Qseq (M') (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (oneC : Config N (SequenceAverages.N0 G.T')) A'
        (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend) +
      (((G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend).ac : ℝ) : ℂ)⁻¹ •
        (PairConcrete.remMap (M') (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
            (oneC : Config N (SequenceAverages.N0 G.T')) (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend)
            A' -
          (((G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend).ac : ℝ) : ℂ) •
            SequenceAverages.Qseq (M') (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
              (oneC : Config N (SequenceAverages.N0 G.T')) A'
              (G.minLbMap hm hm' hmc hmc' Z Z' hΩ hΩX hmM hsm hsm' c hc hend)) =
    SequenceAverages.Qseq (M) (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        (oneC : Config N (SequenceAverages.N0 G.T)) A c +
      ((c.ac : ℝ) : ℂ)⁻¹ •
        (PairConcrete.remMap (M) (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
            (oneC : Config N (SequenceAverages.N0 G.T)) c A -
          ((c.ac : ℝ) : ℂ) • SequenceAverages.Qseq (M) (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
            (oneC : Config N (SequenceAverages.N0 G.T)) A c)
  rw [hQ, hR, hac]

end WGrid
end GridMaps
end CoreLean

end
