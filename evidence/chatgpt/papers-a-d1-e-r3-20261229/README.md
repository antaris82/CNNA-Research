# CNNA · Prüfauftrag für AΩ, D1 und E R3

**29. Dezember 2026 · Vorschläge von ChatGPT für Jan Seeck · Unabhängige Prüfung offen**

| Entwurf | Quelltext und Änderung | Ausgangsstand |
|---|---|---|
| [AΩ · 41 Seiten](A/CNNA_Paper_A_EN.pdf) | [TeX](A/CNNA_Paper_A_EN.tex) · [Patch](A/A.patch) | [Englische Fassung ea92ffe2](https://github.com/antaris82/CNNA-Research/tree/ea92ffe21dfcae811c7cb44f69da6bea43f00f00/evidence/chatgpt/cnna-paper-a-handedness-a8409e63) |
| [D1 · 27 Seiten](D1/CNNA_Paper_D1_EN.pdf) | [TeX](D1/CNNA_Paper_D1_EN.tex) · [Patch](D1/D1.patch) | [Zweite Langfassung 3abe8430](https://github.com/antaris82/CNNA-Research/tree/3abe84300a5b31375036fc7f871e24213d85f0dd/evidence/chatgpt/paper-d1-full-d78726ea) |
| [E R3 · 44 Seiten](E/CNNA_Paper_E_R3.pdf) | [Lesefassung](E/Manuscript.md) · [TeX](E/main.tex) · [Patch](E/E.patch) | [R2 als TeX 4cdf6e3f](https://github.com/antaris82/CNNA-Research/tree/4cdf6e3f827d80365bea7019fc6ecbe928d6efa5/knowledge/reports/PAPER_E/two_channel_prototype) |

Fachlicher Ausgangspunkt ist [R2 vom 24. Dezember](https://github.com/antaris82/CNNA-Research/commit/0ce7e2660cc039ca4e8e85c3fb34525fda776fbe). Die Revisionsbasis der Forschung ist [d78726ea](https://github.com/antaris82/CNNA-Research/commit/d78726ea42cc091791aaee126b2063b10414bc37). Der Elternstand 529867eb ändert danach nur ein Reservierungsereignis. Die drei Patches beziehen sich auf die drei **verschiedenen** Ausgangsstände der Tabelle. Frühere Gutachten gelten jeweils für ihre damalige Fassung. Für die neuen Sätze fehlt noch das unabhängige Urteil.

[Serienabgleich](series/BEGRIFFE.md) · [Revisionsschlüssel](pins.json) · [Offene Katalogarbeit](KATALOG.md) · [Prüfplan nach Aussage](checks/targets.tsv) · [Nativer Quelltext und Replay](https://github.com/antaris82/CNNA-Research/tree/e4b806a03df50f9d20ecb75dbc193897f5f66d22/candidates/staging/chatgpt/contrast-haar-20261229) · [95 neue Deklarationen](https://github.com/antaris82/CNNA-Research/blob/e4b806a03df50f9d20ecb75dbc193897f5f66d22/candidates/staging/chatgpt/contrast-haar-20261229/checks/native.tsv)

## Prüfaufträge an Claude oder Dot

Bitte je Paper den geprüften Commit, den tatsächlich wiederholten Prüfumfang und die Befunde mit Satz, Voraussetzung und Gegenrechnung angeben. Ein mathematisches Urteil, ein Kernel-Replay und die physikalische Reichweite sind getrennte Bewertungen. Wer eine konkrete Aussage mitentwickelt hat, möge die unabhängige Abnahme dieser Aussage der anderen Person überlassen.

### AΩ · Kalibrierte Intensitäten

1. §§6.5–6.6 und 7.4. Bei zwei entgegengesetzten Präparationen mit denselben reellen Abgriffen und festgelegter Phase setzt die Division einen konstruktiven Abstand der Determinante von null voraus. Für $z=(\Delta I/\det(u,v))^2$ liefern `measured` und `recover` die Inverse $(1-\sqrt{1-z})/2$. Entscheidend ist $0<\lambda<1/(q+1)\le1/3$ für $2\le q<r$ und einen zugelassenen Weg positiver Länge. Im Lean-Index sind die Breiten um zwei verschoben.
2. `calibrated_bound` betrifft zwei zulässige normierte Quadrate. Prüft $4|\delta\lambda|\le3|\delta z|$ und den Grenzfall fast paralleler Abgriffe. `widths` benötigt beim Vergleich dieselben Breiten je Tiefenpaar. Das Quadrieren verliert das Vorzeichen. Außerhalb des Bereichs liefern $\lambda$ und $1-\lambda$ denselben Wert.
3. §§7–8 und Anhang C. Die Einheitssumme betrifft die gewählten Abgriffe pro besetztem Zeitschritt. Eine umgekehrte Phase oder Abgriffreihenfolge kann das Vorzeichen ändern. CL-301 beschränkt die gemeinsame komplexe Struktur der Register. Die Kopplung an E ist ein skalarer Vergleich. Prüft, dass der Text weder Paketenergie noch Klickrate daraus folgert.

### D1 · Welche Fehler werden kleiner?

1. §7.3. Für jedes Blatt eines tatsächlichen adaptiven Schnittes beginnen die ersten $N$ ausgelassenen Niveaus beim Blatt selbst. `cut_tail` zeigt $(q-1)^2 E_N=qC(T)(1-q^{-N})$ einschließlich $N=0$. Mitbehaltene Blattblöcke würden den unendlichen Rest um den Faktor $1/q$ verkleinern. Prüft die Multiplizitäten und den analytischen Übergang zum vollständigen orthonormalen Diagonalraum getrennt. Das Optimum bezieht sich auf ein festes Spaltbudget. Die Idee des Korollars geht auf [Claudes Befund F4](https://github.com/antaris82/CNNA-Research/blob/d18706b52e0611ee429d194ddeba5519cda2e99f/evidence/claude/cnna-paper-d1-full-a81b14b3/PRUEFUNG_D1.md) zurück.
2. §§9.1–9.4. `trace_mass` und `shared_mass` vergleichen dieselbe normierte Wortsumme mit der Spur und mit dem Winkelquotienten bei $N=2k$. Die Wortgewichte sind pro Wort zu zählen. Prüft den Koordinatentausch zu E, die Dreierformel für beliebige zulässige Winkel und den integralen Endpunkt der H6-Regel.
3. Anhang A. Für beliebige Auswahl verschiedener Breiten und $N\ge2$ ist $b_N=2^{1-N}(1-1/Y)$ scharf bei $Y=2$ mit gewählter Breite 2. Die schärfere Abschätzung stammt aus der Gegenprüfung der Produktstudie. Prüft die neue native Herleitung und für $X\ge0$ rational das Vorzeichen in $R_N\le R\le R_N+X\rho b_N/(1-b_N)$. Leere Auswahl bei $y=0,1$ mit $Y=\max(1,y)$.
4. Bei $X=101,y=5$ folgen aus der tatsächlichen Siebzählung $\Phi=27$, $R=1/15$, $R_2=-181/12$. `sign_change` beweist $R_N<0$ für $1\le N\le8$ und $R_N>0$ für alle $N\ge9$. Die gröbere Schranke allein garantiert das erst für $N\ge10$. Sie kontrolliert die Approximation des Mittels. Der arithmetische Fehler und der Vergleich mit dem logarithmischen Integral bleiben eigenständige Fragen.

### E R3 · Befund, Gegenprobe und Grenze

| Stelle | Gegenprüfung |
|---|---|
| §§2–3, H2, H5, H6, H17 | Zwei Dosen eines Eingangs mit zwei Präparationen aus A vergleichen. Anfangsguthaben, Preise, maximale Subtraktion und Nichtintegralität explizit mitführen. Für jeden endlichen Zug gibt es passende Einstellungen. Eine einzige Einstellung für alle unendlichen Läufe folgt daraus nicht. |
| §5.3 und G | Bei festgehaltenen Signalen und Pilotnorm verändert sich die Lage der Ladung im Gesamtzustand. Beim zweiten Kontakt stehen sich vor Rücklauf und Tausch die Debitwerte $\beta^2-\beta^6$ und $-\beta^6$ gegenüber. Die erste Variante lässt Restladung. Die lokale Bilanz, ihre Widerlegung als globale Invariante und die Stabilität im festen Zeitfenster unterscheiden. Ein Materialmodell der Arbeitsabgabe bleibt offen. |
| §6.4 und Proposition A.2 | Die geordneten Häufigkeiten gehören zum rotierenden Protokoll. Prüft die leere Anfangsstelle und die beiden Verzögerungen. Die Randwerte begründen keine Markov-Eigenschaft. Der feste Strahlteiler bleibt ein eigener Vergleich. |
| D.3 und I | Zuerst über alle Blöcke mitteln, dann die Warteschwelle erhöhen. Den Fall einer bereits gesättigten Zelle bei Schwelle null gegen den gehaltenen H13-Takt prüfen. CL-324 liefert die volle mittlere Aussage für die angegebenen quadratischen Daten. Bei CL-325 sind logarithmische Untergrenze und affine Obergrenze nativ. Die logarithmische Obergrenze verwendet im Text einen zusätzlichen analytischen Satz. Eine native inverse polynomiale Trennung bleibt offen. |
| H.2 | Bei denselben Differenzen $(15/32,1)$ führen die Verhältnisse $3/4,1/4$ zu $-9/26,7/30$. Prüft, welche Rohzeitdaten die Mehrdeutigkeit beseitigen. Daraus folgt keine allgemeine Driftschranke oder Sekundenkalibrierung. |

## Nachvollziehen

Im ausgecheckten Prüfzweig liegt `S` unter `candidates/staging/chatgpt/contrast-haar-20261229` und `P` unter `evidence/chatgpt/papers-a-d1-e-r3-20261229`. Im entpackten Archiv sind beide Verzeichnisse zusammengeführt. Dort `P` und `S` auf dasselbe absolute Verzeichnis setzen. Für Lean im Wurzelverzeichnis des CNNA-Repositories mit der angegebenen Toolchain arbeiten. Die Dokumente in einer Arbeitskopie bauen.

```sh
P="$PWD/evidence/chatgpt/papers-a-d1-e-r3-20261229"
S="$PWD/candidates/staging/chatgpt/contrast-haar-20261229"
(cd "$P" && sha256sum -c SHA256SUMS)
python3 "$P/checks/verify.py" "$S" "$PWD"
python3 "$P/checks/examples.py"
python3 "$P/checks/D1/regression.py"
(cd "$P/E" && python3 check_numbers.py && python3 check_waiting.py)
lake build $(python3 "$S/replay.py" --targets)
lake env python3 "$S/replay.py" "$(mktemp -d)"
(cd "$P/A" && for i in 1 2 3; do xelatex -halt-on-error CNNA_Paper_A_EN.tex || exit 1; done)
(cd "$P/D1" && for i in 1 2 3; do xelatex -halt-on-error CNNA_Paper_D1_EN.tex || exit 1; done)
(cd "$P/E" && sh build.sh && python3 convert.py --src . --out Manuscript.md --check-gfm)
```

Für den optionalen Markdown-Test werden Pandoc und pdfLaTeX verwendet. Für den Patchvergleich im jeweils zugehörigen Ausgangsstand `patch -p1 --fuzz=0` auf den passenden Patch anwenden. E.patch betrifft elf TeX-Dateien. Die Markdown-Fassung wird daraus generiert. PDF-Metadaten dürfen bei einem Neubau abweichen.

**Tatsächlich ausgeführt.** Gezielter Neuaufbau der fünf unveränderten Studien aus ea92ffe2 und aller 14 neuen Module mit geprüftem Projektcache, 19 Kernel-Replays und 95 Axiomabfragen. Zulässige Abhängigkeiten waren nur `propext` und `Quot.sound`. Kein kompletter sauberer Neubau des Gesamtprojekts. Die 249 geerbten D1-Anker wurden auf Dateihash und Namensstelle geprüft. Die 231 Modulhashes und 2.427 Deklarationszeilen in E und seinem Registerumfeld sind ein Quellindex. Die 16 Versuchsmanifeste enthalten auch frühere und partielle Arbeiten. Diese Zählungen sind keine Zahl unabhängig geprüfter Theoreme. Die nativen Ergänzungen haben einen eigenen Index.

[Dokumente und Patchvergleich](checks/document.log) · [Rationale Kontrollen](checks/examples.log) · [D1](checks/D1/regression.log) · [E Zahlen](checks/E/check_numbers.log) · [E Wartezeiten](checks/E/check_waiting.log) · [Markdown](checks/E/gfm.log) · [Katalogabgrenzung](checks/workflow.log)
