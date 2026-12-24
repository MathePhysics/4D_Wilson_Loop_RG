module

public import CoreLean.DomainPair8
public import CoreLean.LASpaceLayer
public import CoreLean.LAConsts
public import CoreLean.LASrcTransport
public import CoreLean.LAPairPush
public import CoreLean.LADivMap

@[expose] public section

/-! # The quadruple of a representative under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "its quadruples `q₁` are the transports of those
of the given one". The quadruple `q₁ = (𝐔, K, ψ, p″)` of a representative (`repQuad`) has the configuration of the pair,
the forms `K`, `ψ`, and at the interior bonds of `X` the form `p″ = p + D^*_UK − D^*_𝐔K + D_Uψ − D_𝐔ψ`, zero elsewhere.
At the image of a site of `X̂` the configuration of the transported pair is that of the pair (`pairConfig_push`); at the
image of a fine site of `X` the transported forms are the forms (`GridMap.transport_map`); the interior bonds correspond
(`interior_mapW_iff`), and the differences there read the configurations and the forms at the corresponding places
(`Ds2_map`, `D0_map`). So the two quadruples agree at the corresponding sites of the boxes of the radius `4` about a set
whose boxes lie in the fine sites of `X` (`repQuad_push`, `repQuad_qbox4`).
* `repQuad_push`, `repQuad_qbox4`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge SequenceAverages RetainedSmallField SequenceIndex LatticePaths RetainedGauge
  RetainedVariational SequenceOperators RetainedUnit WalkLocal PairConcrete

namespace WGrid

variable {G : WGrid} {N : ℕ} [NeZero N]

/-- **The quadruple of the transported representative at the image of a site of `X̂`** (see the module
documentation). -/
theorem repQuad_push {X : Set (Tor (ellT G.T.L G.T.mT))} {X' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X') (q r : PairOn (N := N) G.T X)
    (K : Form2 N (SequenceAverages.N0 G.T)) (ψ : Form0 N (SequenceAverages.N0 G.T)) (p : Form1 N (SequenceAverages.N0 G.T))
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) :
    let Φ := repQuad G.S G.n G.mw G.hmw G.hC q r.1 K ψ p
    let Φ' := repQuad G.S' G.n G.mw G.hmw' G.hC' (pairPush hXX hXX' q) (pairPush hXX hXX' r).1
      (fun μ ν => G.τ.transport (fineSet G.T X) 0 (K (G.τ.σ.symm μ) (G.τ.σ.symm ν))) (G.τ.transport (fineSet G.T X) 0 ψ)
      (fun μ => G.τ.transport (fineSet G.T X) 0 (p (G.τ.σ.symm μ)))
    (∀ μ, Φ'.U (G.τ.σ μ) (G.τ.map x) = Φ.U μ x) ∧
    (x ∈ fineSet G.T X → (∀ μ ν, Φ'.K (G.τ.σ μ) (G.τ.σ ν) (G.τ.map x) = Φ.K μ ν x) ∧ Φ'.ψ (G.τ.map x) = Φ.ψ x) ∧
    (∀ μ, Φ'.p (G.τ.σ μ) (G.τ.map x) = Φ.p μ x) := by
  intro Φ Φ'
  have hN : 7 ≤ SequenceAverages.N0 G.T := by have := G.eight_lt_N0; omega
  have hN' : 7 ≤ SequenceAverages.N0 G.T' := by have := G.eight_lt_N0; omega
  have hq := fun y (hy : y ∈ G.X) μ => pairConfig_push hXX hXX' q hy μ
  have hr := fun y (hy : y ∈ G.X) μ => pairConfig_push hXX hXX' r hy μ
  have hrb : ∀ μ y, y ∈ bondsOf (fineSet G.T X) μ →
      supportedConfigValue G.S' (fineSet G.S' X') (pairPush hXX hXX' r).1 (G.τ.σ μ) (G.τ.map y) =
        supportedConfigValue G.S (fineSet G.S X) r.1 μ y := fun μ y hy => hr y (hXX hy.1) μ
  have hqb : ∀ μ y, y ∈ bondsOf (fineSet G.T X) μ →
      pairConfig G.S' (pairPush hXX hXX' q) (G.τ.σ μ) (G.τ.map y) = pairConfig G.S q μ y := fun μ y hy => hq y (hXX hy.1) μ
  have hK : ∀ μ ν y, y ∈ fineSet G.T X → G.τ.transport (fineSet G.T X) 0
      (K (G.τ.σ.symm (G.τ.σ μ)) (G.τ.σ.symm (G.τ.σ ν))) (G.τ.map y) = K μ ν y := fun μ ν y hy => by
    simp only [Equiv.symm_apply_apply]
    exact G.τ.transport_map 0 _ hy (hXX hy)
  have hψ : ∀ y, y ∈ fineSet G.T X → G.τ.transport (fineSet G.T X) 0 ψ (G.τ.map y) = ψ y :=
    fun y hy => G.τ.transport_map 0 _ hy (hXX hy)
  have hac : PairConcrete.aC G.S' = PairConcrete.aC G.S := G.aC_eq
  refine ⟨fun μ => hq x hx μ, fun hxW => ⟨fun μ ν => hK μ ν x hxW, hψ x hxW⟩, fun μ => ?_⟩
  have hint : IsInteriorBond G.S' (fineSet G.S' X') (G.τ.σ μ) (G.τ.map x) ↔ IsInteriorBond G.S (fineSet G.S X) μ x := by
    have := interior_mapW_iff G.τ hN hN' hXX hx μ
    rw [hXX'] at this
    exact this
  show (if IsInteriorBond G.S' (fineSet G.S' X') (G.τ.σ μ) (G.τ.map x) then _ else 0) =
    (if IsInteriorBond G.S (fineSet G.S X) μ x then _ else 0)
  by_cases hi : IsInteriorBond G.S (fineSet G.S X) μ x
  · rw [if_pos (hint.2 hi), if_pos hi, hac]
    have eA : G.τ.transport (fineSet G.T X) 0 (p (G.τ.σ.symm (G.τ.σ μ))) (G.τ.map x) = p μ x := by
      rw [Equiv.symm_apply_apply]
      exact G.τ.transport_map (Y := fineSet G.T X) 0 (p μ) hi.1.1 (hXX hi.1.1)
    have eB := Ds2_map G.τ hN hN' hXX (PairConcrete.aC G.S) (K' := fun μ ν => G.τ.transport (fineSet G.T X) 0
      (K (G.τ.σ.symm μ) (G.τ.σ.symm ν))) hrb hK hi
    have eC := Ds2_map G.τ hN hN' hXX (PairConcrete.aC G.S) (K' := fun μ ν => G.τ.transport (fineSet G.T X) 0
      (K (G.τ.σ.symm μ) (G.τ.σ.symm ν))) hqb hK hi
    have eD := D0_map G.τ hN hN' hXX (PairConcrete.aC G.S) hrb hψ hi.1
    have eE := D0_map G.τ hN hN' hXX (PairConcrete.aC G.S) hqb hψ hi.1
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) eA (congrArg₂ (· - ·) eB eC)) (congrArg₂ (· - ·) eD eE)
  · rw [if_neg (fun h' => hi (hint.1 h')), if_neg hi]

/-- **The two quadruples agree on the boxes of the radius `4`** about a set whose boxes lie in the fine sites of `X`. -/
theorem repQuad_qbox4 {X : Set (Tor (ellT G.T.L G.T.mT))} {X' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' X') (q r : PairOn (N := N) G.T X)
    (K : Form2 N (SequenceAverages.N0 G.T)) (ψ : Form0 N (SequenceAverages.N0 G.T)) (p : Form1 N (SequenceAverages.N0 G.T))
    {Z : Set (Tor (ellT G.T.L G.T.mT))}
    (hbox : ∀ x ∈ G.T.ef ⁻¹' Z, ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ fineSet G.T X) :
    G.QBox4 Z (repQuad G.S G.n G.mw G.hmw G.hC q r.1 K ψ p)
      (repQuad G.S' G.n G.mw G.hmw' G.hC' (pairPush hXX hXX' q) (pairPush hXX hXX' r).1
        (fun μ ν => G.τ.transport (fineSet G.T X) 0 (K (G.τ.σ.symm μ) (G.τ.σ.symm ν))) (G.τ.transport (fineSet G.T X) 0 ψ)
        (fun μ => G.τ.transport (fineSet G.T X) 0 (p (G.τ.σ.symm μ)))) := fun x hx w hw => by
  have hW := hbox x hx w hw
  obtain ⟨h1, h2, h3⟩ := repQuad_push hXX hXX' q r K ψ p (hXX hW)
  exact ⟨hXX hW, h1, (h2 hW).1, (h2 hW).2, h3⟩

end WGrid

end GridMaps
end CoreLean
