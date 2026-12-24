module

public import CoreLean.RemBoxEnl
public import CoreLean.ParamZ

@[expose] public section

/-! # The cubes of the rows of `Z(σ)`

The proof of `lem:remainder-local`(ii): the field with parameters reads the data on the rows of
`Z(σ) = ⋃{□̃⁴ | □ ∈ 𝒟, □̃⁹ ⊆ Y(σ)}` (`ZSigma`), and the maps of the unit lattice are needed at the bonds of `𝖼(𝒪)` of
those rows and at their neighbours, the bonds `c'` with `b₀(c') ∈ B¹(c)`. If the first end of `b₀(c)` lies in `Z(σ)`,
it lies in `□̃⁴` of a cube `□` with `□̃⁹ ⊆ Y(σ)` (`ef` is injective), the box of `c` lies in `□̃⁵`
(`box_of_lbc_enl`), and so do the first ends of the neighbours (`central_row_cube`). A row of the layer `n` whose bond
is `b₀(c)` is the layer bond of `b₀(c)` (`lbc_eq_of_row`).
* `lbc_eq_of_row`, `central_row_cube`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {S : SeqDom} {n : ℕ}

/-- **A row of the layer `n` whose bond is `b₀(c)` is the layer bond of `b₀(c)`.** -/
lemma lbc_eq_of_row (hn : n < S.k) (c₀ : {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n})
    (c : LBond (oldSeq S n)) (hsc : c.scale = n)
    (hb : cb (hS S) S.mT S.k n c₀.1 = (c.val.2.2, crd S n c.val.2.1)) : lbc hn c₀ = c := by
  refine lbOf_eq ?_
  have hT : c.val.2.1 ∈ S.TL n := by
    have h := c.property.2.1
    have e : c.val.1 = n := hsc
    rw [e] at h
    exact h
  have h1 : (cb (hS S) S.mT S.k n c₀.1).2 = crd S n c.val.2.1 := congrArg Prod.snd hb
  have h2 : (cb (hS S) S.mT S.k n c₀.1).1 = c.val.2.2 := congrArg Prod.fst hb
  rw [h1, h2, levelPoint_crd S hn.le hT]
  ext
  · exact hsc.symm
  · rfl
  · rfl

variable (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC

/-- **The cube of a row of `Z(σ)`**: if the first end of `b₀(c₀)` lies in `Z(σ)`, there is a cube `□` of the domain
with `□̃⁹ ⊆ Y(σ)` whose `□̃⁵` contains the first ends of `b₀(c₀)` and of the `b₀(c')` in `B¹(c₀)`. -/
lemma central_row_cube (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {hM : 12 ≤ (T).L ^ (T).mM} {hR : 12 * (T).L ≤ (T).R}
    {ΩD : Set (Tor (ellT (T).L (T).mT))} {hD : GridDirichlet T hM hR ΩD} (h3L : 3 * S.L ≤ S.L ^ mw)
    (hR7 : 7 ≤ S.R) {m : ℕ} {Yc σ : Set (Tor (ellT (T).L (T).mT))}
    (c₀ : {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n})
    (hZ : (lbc hn c₀).val.2.1 ∈ ZSigma (S := T) hD m n Yc σ) :
    ∃ q : Cube T hM hR, (toDomainsDirichlet _ hM hR hD).InD q ∧ enl q 9 ⊆ YSigma (S := T) m n Yc σ ∧
      ∀ c' (hc' : c' ∈ cO S n), (c' = c₀.1 ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀.1) (hS S) c₀.1.1
          (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
        LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c', hc'⟩) ∈ enl (S := T) q 5 := by
  obtain ⟨q, hq, h9, x, hx4, hxe⟩ := hZ
  have hinj : Function.Injective (T).ef := Lattices.emb_injective (T).Lpos (SequenceAverages.N0_eq T)
  have hx : LayerBump.initialFine (oldSeq S n) (lbc hn c₀) = x :=
    hinj ((LayerBump.ef_initialFine (oldSeq S n) (lbc hn c₀)).trans hxe.symm)
  have hx4' : LayerBump.initialFine (oldSeq S n) (lbc hn c₀) ∈ enl (S := T) q 4 := by rw [hx]; exact hx4
  refine ⟨q, hq, h9, fun c' hc' hr => ?_⟩
  rcases hr with e | hb
  · subst e
    exact CoreLean.WalkFamilies.enl_mono q (by norm_num) hx4'
  · have hbox := box_of_lbc_enl mw hmw hC hn hlev hD h3L (r := 4) (by omega) hq c₀ hx4'
    exact hbox (bond_mem_boxR hn hb (central_mem_bO S hn c' hc'))

end WalkFamilies
end CoreLean
