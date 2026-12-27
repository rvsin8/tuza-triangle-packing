/- The split lemma: Section 4 of Five.tex at the level of groups, kernel-checked. -/
import SplitLoader
namespace Tuza
universe u
load_split splitdag "dag/split.json"

/-- **Section 4.** Let the valid groups pairwise conflict (packing number at most one) and suppose
that no two resources cover them. Then there are two witnessed triangles of groups whose lifts
have no common mark and leave a positive even interval unused. -/
theorem split_lemma {G : Type u} (M : Chains G) (hp : PackLE M.toSys 1)
    (hq : CoverGE M.toSys 3) : Split M := split_of_root splitdag.root M hp hq

end Tuza
#print axioms Tuza.split_lemma
