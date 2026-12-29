module

public import CoreLean.WilsonLoop.Core.UnitForm

/-!
# The data of the form of the unit lattice along an equality of sizes

The form of the unit lattice (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:unit-form`,
`Core/UnitForm.lean`) is defined on the unit lattice `Site (L * m)` of a block lattice `Site m`.
Two descriptions of the same step can give the block lattice two sizes which are equal only
propositionally: the lattice `T^{(n+1)}` of the scales has `cellNum (n + 1)` sites per side,
upstream's lattice of the level `n + 1` has `nn h m_𝕋 k (n + 1)`; and the side `L` of the blocks may
be the `L` of two structures (`Scales.L` and `Lattices.SeqDom.L`) equal only after unfolding.  This
file transports the data of the form along equalities `L = L'`, `m = m'`, and shows that the form is
invariant: the form of the transported data at the transported forms is the form of the data.

## Main definitions

* `CoreLean.WilsonLoop.CoordinateSets.cast eL e`: the sets of a setting of the coordinates on the
  block lattice with `m' = m` sites per side, with blocks of side `L' = L`.
* `CoreLean.WilsonLoop.UnitFormData.cast eL e`: the data of the form on that block lattice: the
  same sequence, pair, constant and scale, the transported sets and sites.

## Main statements

* `CoreLean.WilsonLoop.UnitFormData.cast_rfl`, `cast_cast`: the transport along `rfl` is the
  identity, and transports compose.
* `CoreLean.WilsonLoop.UnitFormData.config_cast`, `embed_cast`: the average `V^{(n)}` and the
  embedding of the transported data are the transported ones.
* `CoreLean.WilsonLoop.unitForm_cast`, `unitFormSum_cast`: the form of the transported data at
  the transported forms is the form of the data.
* `CoreLean.WilsonLoop.unitQ_cast_apply_cast`: `Q̃` of the transported configuration at the
  transported form and bond is `Q̃` of the configuration.

## Implementation notes

The sequence, the pair, the constant `𝖺` and the scale of the transported data are those of the
data by definition, so that the operators of the pair are untouched; only the sizes of the
lattices of the sets of bonds and of the sites of `𝐆^{(2)}` move.  The proofs reduce to `eL = rfl`,
`e = rfl` by `subst`.  Transporting along `L = L'` as well lets a statement have the exact type of
upstream's (whose `L` is `SeqDom.L`), so that `rw` works in it.  The statements about the
transported forms (`config_cast`, `embed_cast`, `unitForm_cast`) take any proof
`h : L * m = L' * m'` of the equality of the sizes of the unit lattices, so that a caller passes
the one at hand.  The bonds and the sites are transported by `Site.bondCastEquiv` and
`Site.castEquiv` (`Lattice/ConfigCast.lean`).

## References

* Core, `def:unit-form`, `def:coordinate-setting`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

/-! ### The sets of the coordinates -/

namespace CoordinateSets

variable {L L' L'' m m' m'' : ℕ}

/-- **The sets of a setting of the coordinates along equalities of sizes**, of the side `L` of the
blocks and of the block lattice: the bonds of `𝖼'` and of `𝖻'` transported to the block lattice
with `m' = m` sites per side and to its unit lattice with `L' * m'` sites per side. -/
def cast (eL : L = L') (e : m = m') (s : CoordinateSets L m) : CoordinateSets L' m' where
  coarse := s.coarse.map (Site.bondCastEquiv e).toEmbedding
  fine := s.fine.map (Site.bondCastEquiv (congrArg₂ (· * ·) eL e)).toEmbedding
  unitCentralBond_mem c hc := by
    subst eL e
    simpa using s.unitCentralBond_mem c (by simpa using hc)

variable (eL : L = L') (e : m = m') (s : CoordinateSets L m)

theorem coarse_cast : (s.cast eL e).coarse = s.coarse.map (Site.bondCastEquiv e).toEmbedding :=
  rfl

theorem fine_cast :
    (s.cast eL e).fine = s.fine.map (Site.bondCastEquiv (congrArg₂ (· * ·) eL e)).toEmbedding :=
  rfl

variable {eL e s}

@[simp]
theorem mem_coarse_cast {c : Fin 4 × Site m'} :
    c ∈ (s.cast eL e).coarse ↔ (c.1, c.2.cast e.symm) ∈ s.coarse := by
  subst e
  simp [coarse_cast]

@[simp]
theorem mem_fine_cast {b : Fin 4 × Site (L' * m')} :
    b ∈ (s.cast eL e).fine ↔ (b.1, b.2.cast (congrArg₂ (· * ·) eL e).symm) ∈ s.fine := by
  subst eL e
  simp [fine_cast]

variable (s)

@[simp]
theorem cast_rfl : s.cast rfl rfl = s := by
  ext <;> simp

@[simp]
theorem cast_cast (eL : L = L') (e : m = m') (eL' : L' = L'') (e' : m' = m'') :
    (s.cast eL e).cast eL' e' = s.cast (eL.trans eL') (e.trans e') := by
  subst eL e eL' e'
  simp

end CoordinateSets

/-! ### The data of the form -/

namespace UnitFormData

variable {L L' L'' m m' m'' : ℕ}

/-- **The data of the form of the unit lattice along equalities of sizes**, of the side `L` of the
blocks and of the block lattice (Core, `def:unit-form`): the same sequence, pair, constant `𝖺` and
scale, the lattice `T^{(n)}` identified with the unit lattice, with `L' * m'` sites per side, of
the block lattice with `m' = m` sites per side, and the sets of the coordinates and the sites of
`𝐆^{(2)}` transported there. -/
def cast (eL : L = L') (e : m = m') (d : UnitFormData N L m) : UnitFormData N L' m' where
  S := d.S
  r := d.r
  U := d.U
  J := d.J
  aa := d.aa
  n := d.n
  nn_eq := d.nn_eq.trans (congrArg₂ (· * ·) eL e)
  sets := d.sets.cast eL e
  gaugeSites := d.gaugeSites.map (Site.castEquiv e).toEmbedding

variable (eL : L = L') (e : m = m') (d : UnitFormData N L m)

/-! The sequence, the pair, the constant and the scale are those of the data. -/

@[simp] theorem cast_S : (d.cast eL e).S = d.S := rfl

@[simp] theorem cast_r : (d.cast eL e).r = d.r := rfl

@[simp] theorem cast_U : (d.cast eL e).U = d.U := rfl

@[simp] theorem cast_J : (d.cast eL e).J = d.J := rfl

@[simp] theorem cast_aa : (d.cast eL e).aa = d.aa := rfl

@[simp] theorem cast_n : (d.cast eL e).n = d.n := rfl

@[simp] theorem pair_cast : (d.cast eL e).pair = d.pair := rfl

@[simp] theorem cast_sets : (d.cast eL e).sets = d.sets.cast eL e := rfl

theorem cast_gaugeSites :
    (d.cast eL e).gaugeSites = d.gaugeSites.map (Site.castEquiv e).toEmbedding :=
  rfl

variable {eL e d} in
@[simp]
theorem mem_cast_gaugeSites {y : Site m'} :
    y ∈ (d.cast eL e).gaugeSites ↔ y.cast e.symm ∈ d.gaugeSites := by
  subst e
  simp [cast_gaugeSites]

@[simp]
theorem cast_rfl : d.cast rfl rfl = d := by
  ext <;> simp

@[simp]
theorem cast_cast (eL' : L' = L'') (e' : m' = m'') :
    (d.cast eL e).cast eL' e' = d.cast (eL.trans eL') (e.trans e') := by
  subst eL e eL' e'
  simp

/-- The average `V^{(n)}` of the transported data is the transported average. -/
theorem config_cast (h : L * m = L' * m') : (d.cast eL e).config = d.config.cast h := by
  subst eL e
  simp

/-- The embedding of the forms of the transported data in the functions on the bonds of the layers
reads the forms back on the unit lattice of the data. -/
theorem embed_cast (h : L * m = L' * m') (B : Form1 N (L * m)) :
    (d.cast eL e).embed (Form1.cast h B) = d.embed B := by
  subst eL e
  rfl

end UnitFormData

/-! ### The form along an equality of sizes -/

section Form

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L L' m m' : ℕ} [NeZero (L * m)]
  [NeZero (L' * m')] (eL : L = L') (e : m = m') (d : UnitFormData N L m)

/-- **The unsymmetrised form is invariant under the transport of the block lattice**: the form
`β` of the transported data at the transported forms is `β` of the data. -/
theorem unitFormSum_cast (h : L * m = L' * m') (B B' : Form1 N (L * m)) :
    unitFormSum hG (d.cast eL e) (Form1.cast h B) (Form1.cast h B') = unitFormSum hG d B B' := by
  subst eL e
  simp

/-- **The form of the unit lattice is invariant under the transport of the block lattice** (Core,
`def:unit-form`): the form of the transported data at the transported forms is the form of the
data. -/
theorem unitForm_cast (h : L * m = L' * m') (B B' : Form1 N (L * m)) :
    unitForm hG (d.cast eL e) (Form1.cast h B) (Form1.cast h B') = unitForm hG d B B' := by
  subst eL e
  simp

omit [NeZero N] in
include eL in
/-- **`Q̃` is invariant under the transport of the block lattice** (Core, `def:unit-average`(i)):
`(Q̃ B)(c)` of the transported configuration, at the transported form and the transported bond `c`
of the block lattice, is `(Q̃ B)(c)`. -/
theorem unitQ_cast_apply_cast (r : ℝ) (h : L * m = L' * m') (V : Config N (L * m))
    (B : Form1 N (L * m)) (μ : Fin 4) (y : Site m) :
    unitQ r L' (V.cast h) (Form1.cast h B) μ (y.cast e) = unitQ r L V B μ y := by
  subst eL e
  rfl

end Form

end WilsonLoop

end CoreLean
