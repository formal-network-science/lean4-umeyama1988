module

public import AlgorithmAnalysis.RAM.Notation
public import Umeyama1988.External.PapadimitriouSteiglitz1982.Potentials

/-! # The Hungarian method: the program

The input is the number `"n"` and the matrix `"x"`. The rows are inserted one at a time. The program
uses, for a row `i` and a column `j`, both below `n`:

* `"r"[i]`: the index `n i` of the first entry of the row `i` in `"x"`;
* `"u"[i]` and `"v"[j]`: the potentials;
* `"c"[j]`: the row of the column `j`, or `n` when the column is free, and `"c"[n]`: the row that is
  being inserted, as if it belonged to an additional column `n`, the root;
* `"d"[j]`: `1` when the column `j` is in the alternating tree, and `0` otherwise;
* `"l"[j]`: for `j` outside the tree, the least slack `u i + v j - x i j` over the rows `i` of the
  tree;
* `"w"[j]`: the column of the tree whose row gives this slack.

The output is the array `"p"`, which gives the column of each row. -/

@[expose] public section

namespace External.PapadimitriouSteiglitz1982

open AlgorithmAnalysis.RAM

/-- `u i` becomes the largest entry of the row `i`, `r i` the index of its first entry, `v` zero,
and all columns are free. -/
def prepare : Program :=
  "o" ≔ 𝟎 ;;
  .forLt "i" "n" ("r"⟦"i"⟧ ≔ "o" ;; "u"⟦"i"⟧ ≔ᵣ "x"⟪"o"⟫ᵣ ;;
    .forLt "j" "n" (.cond ("u"⟪"i"⟫ᵣ <ᵣ "x"⟪"o"⟫ᵣ) ("u"⟦"i"⟧ ≔ᵣ "x"⟪"o"⟫ᵣ) .skip ;;
      "o" ≔ .succ "o")) ;;
  .forLt "j" "n" ("v"⟦"j"⟧ ≔ᵣ .zero ;; "c"⟦"j"⟧ ≔ "n")

/-- The tree of the row `i` starts with the root. -/
def startTree : Program :=
  "c"⟦"n"⟧ ≔ "i" ;; "d"⟦"n"⟧ ≔ 𝟏 ;; "o" ≔ "r"⟪"i"⟫ ;;
  .forLt "j" "n" ("d"⟦"j"⟧ ≔ 𝟎 ;; "w"⟦"j"⟧ ≔ "n" ;;
    "l"⟦"j"⟧ ≔ᵣ ("u"⟪"i"⟫ᵣ +ᵣ "v"⟪"j"⟫ᵣ) -ᵣ "x"⟪"o"⟫ᵣ ;; "o" ≔ .succ "o")

/-- `m` becomes a column of least slack outside the tree. -/
def findLeast : Program :=
  "m" ≔ "n" ;;
  .forLt "j" "n" (.cond ("d"⟪"j"⟫ =ₙ 𝟎)
    (.cond ("m" =ₙ "n") ("m" ≔ "j") (.cond ("l"⟪"j"⟫ᵣ <ᵣ "l"⟪"m"⟫ᵣ) ("m" ≔ "j") .skip)) .skip)

/-- The potentials of the tree change by the least slack: its rows lose it, its columns gain it. -/
def shiftPotentials : Program :=
  "e" ≔ᵣ "l"⟪"m"⟫ᵣ ;;
  .forLt "j" "n" (.cond ("d"⟪"j"⟫ =ₙ 𝟎) ("l"⟦"j"⟧ ≔ᵣ "l"⟪"j"⟫ᵣ -ᵣ "e")
    ("v"⟦"j"⟧ ≔ᵣ "v"⟪"j"⟫ᵣ +ᵣ "e" ;; "u"⟦"c"⟪"j"⟫⟧ ≔ᵣ "u"⟪"c"⟪"j"⟫⟫ᵣ -ᵣ "e")) ;;
  "u"⟦"i"⟧ ≔ᵣ "u"⟪"i"⟫ᵣ -ᵣ "e"

/-- The potentials change so that a column `m` outside the tree has the slack `0`. -/
def tighten : Program :=
  findLeast ;; shiftPotentials

/-- The column `m` enters the tree, and the slacks take its row into account. -/
def growTree : Program :=
  "d"⟦"m"⟧ ≔ 𝟏 ;; "q" ≔ "c"⟪"m"⟫ ;; "o" ≔ "r"⟪"q"⟫ ;;
  .forLt "j" "n" (.cond ("d"⟪"j"⟫ =ₙ 𝟎)
    (.cond ((("u"⟪"q"⟫ᵣ +ᵣ "v"⟪"j"⟫ᵣ) -ᵣ "x"⟪"o"⟫ᵣ) <ᵣ "l"⟪"j"⟫ᵣ)
      ("l"⟦"j"⟧ ≔ᵣ ("u"⟪"q"⟫ᵣ +ᵣ "v"⟪"j"⟫ᵣ) -ᵣ "x"⟪"o"⟫ᵣ ;; "w"⟦"j"⟧ ≔ "m") .skip) .skip ;;
    "o" ≔ .succ "o")

/-- An iteration of the search for a free column. -/
def searchStep : Program :=
  tighten ;; .cond ("c"⟪"m"⟫ =ₙ "n") ("g" ≔ 𝟏) growTree

/-- The columns of the path from the root to `m` take the rows of the columns before them. -/
def augment : Program :=
  .loop ("m" <ₙ "n") ("c"⟦"m"⟧ ≔ "c"⟪"w"⟪"m"⟫⟫ ;; "m" ≔ "w"⟪"m"⟫)

/-- The insertion of the row `i`. -/
def insertRow : Program :=
  startTree ;; "g" ≔ 𝟎 ;; .loop ("g" =ₙ 𝟎) searchStep ;; augment

/-- The columns of the rows, from the rows of the columns. -/
def invert : Program :=
  .forLt "j" "n" ("p"⟦"c"⟪"j"⟫⟧ ≔ "j")

/-- The Hungarian method. -/
def program : Program :=
  prepare ;; .forLt "i" "n" insertRow ;; invert

end External.PapadimitriouSteiglitz1982
