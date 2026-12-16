# Gestore Libreria (per librerie Calibre)

App desktop (Qt) per sfogliare e tenere in ordine una libreria
[Calibre](https://calibre-ebook.com/): una versione snella di Calibre per l'uso
di tutti i giorni, che lavora sulla stessa libreria. Calibre deve restare
installato: l'app usa il suo codice per leggere e scrivere la libreria.

## Funzioni

- **Biblioteca**: elenco dei libri (ultimi aggiunti in alto) con titolo,
  autori e serie; ricerca su titolo, autori, serie e tag; filtri (senza
  tag, senza nazione, con un tag scelto). A destra la scheda del libro
  selezionato con copertina (doppio clic per vederla grande), dati, tag e trama.
  «Modifica libro…» (o doppio clic) cambia titolo, autori, serie e numero, tag,
  editore, data, lingua e trama; con il tasto destro su titolo, autori, serie
  ed editore si cambiano maiuscole e minuscole. Aggiunta e rimozione di un tag
  su più libri.
- **Tag**: ricerca, numero di libri per tag, rinomina, unione, eliminazione
  (anche dei tag inutilizzati), ricerca di nomi simili, traduzione dei tag
  in inglese (con un dizionario dei tag più comuni, anche quelli di Google Books).
- **Autori**: rinomina, unione, ordinamento («Cognome, Nome»), nomi simili.
- **Pulizia autori**: correzioni proposte per doppioni (accenti, nome e
  cognome invertiti), «Cognome, Nome», iniziali, punteggiatura, maiuscole.
- **Nazionalità autori**: aggiunge ai libri il tag con la nazione dell'autore,
  ricavata dai tag già presenti oppure cercata su Wikidata e Wikipedia.
  Le scelte fatte a mano vengono ricordate. Con il tasto destro su un autore
  si può togliere o sostituire una nazione nei suoi libri.
- **↶ Annulla ultima modifica**: ogni modifica si può annullare (fino alle ultime 30) e viene
  annotata nel registro.
- **Informazioni**: «Strumenti ▸ Informazioni…» mostra la versione, la versione
  di Calibre, dove sono salvati impostazioni e backup e il link alle nuove versioni.

## Sicurezza dei dati

- Prima di ogni modifica viene salvata una copia di `metadata.db` in
  `~/.local/share/gestore-calibre/backup` (ultime 30).
- Ogni 10 giorni, all'apertura, l'app copia tutta la libreria (libri e
  database) nella cartella `backup-libreria` accanto al programma (o in
  `~/.local/share/gestore-calibre` se l'app è installata), aggiornando la
  copia precedente: copia solo i file nuovi o cambiati. I file tolti o
  sostituiti non vengono cancellati: finiscono in `<libreria>.rimossi`
  (ultime 3 volte, al massimo un quarto dello spazio della libreria). Se il
  database è danneggiato, mancano molti libri o i file dei libri elencati in
  Calibre non ci sono più sul disco, il backup si ferma e chiede conferma. La voce
  «Strumenti ▸ Backup libreria adesso…» lo fa subito.
- Se Calibre è aperto sulla stessa libreria, le modifiche sono bloccate.
- Se la libreria è nella cartella di Insync, all'apertura l'app mette in pausa
  la sincronizzazione e la riprende alla chiusura (solo se l'aveva fermata lei).
  Il pulsante «Pausa/Riprendi Insync» nell'intestazione la comanda a mano.
  Per disattivare la pausa automatica: `"pausa_insync_automatica": false` in
  `~/.config/gestore-calibre/config.json`.
- Tutte le modifiche passano dalle funzioni interne di Calibre, che tengono
  coerenti database e cartelle dei libri.

## Installazione (Linux Mint, Ubuntu, Debian)

Serve Calibre installato. Si crea il pacchetto con:

```bash
packaging/build-deb.sh
```

e si installa con:

```bash
sudo apt install ./dist/gestore-calibre_2.0.0_all.deb
```

L'app compare nel menu Ufficio e si avvia anche con il comando
`gestore-calibre`. Da installata, la copia periodica della libreria va in
`~/.local/share/gestore-calibre/backup-libreria`. Si disinstalla con
`sudo apt remove gestore-calibre` (impostazioni e backup restano).

## Avvio

Serve Calibre installato (fornisce Python e Qt):

```bash
calibre-debug -e gestore_calibre.py
```

Per usare una libreria diversa da quella aperta in Calibre:

```bash
calibre-debug -e gestore_calibre.py -- --library /percorso/libreria
```

## Ricerca della nazionalità

La ricerca usa le API pubbliche di Wikidata e Wikipedia, rispettandone i
limiti di velocità. La prima volta l'app chiede un indirizzo email facoltativo
da indicare come contatto, come chiede la policy di Wikimedia per gli strumenti
automatici: senza, le ricerche vengono rallentate molto. Si cambia da
«Strumenti ▸ Contatto per Wikidata…» e resta salvato solo sul computer
dell'utente (`~/.config/gestore-calibre/config.json`).
Per riconoscere l'autore giusto vengono inviati il suo nome e il titolo di
un suo libro. Con molti autori l'app chiede conferma e stima la durata.

## Licenza

Software libero distribuito con licenza
[GNU General Public License v3.0 o successiva](LICENSE): puoi usarlo,
modificarlo e ridistribuirlo, purché le versioni modificate restino con la
stessa licenza. Nessuna garanzia.
